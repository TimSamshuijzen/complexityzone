"""Two distinguished prime factors at beta=21/40, h=2 and h=-2.

Run python -B checks/distinguished_primes.py from the Lean directory.
The counts include the multiplicity in v. They impose no prime test on s,t.
"""
import csv
import sys
from math import gcd

import numpy as np
from numba import njit

from determinant_lines import inverse
from short_lines import iroot
from single_twist import character, MOD
from survival import primes_through


def ranges(P):
    # v in (4 P^(1/20), 8 P^(1/20)], e in P times that interval.
    v0, v1 = (iroot(i**20*P, 20) for i in (4, 8))
    e0, e1 = (iroot(i**20*P**21, 20) for i in (4, 8))
    return v0, v1, e0, e1


@njit
def count(p, v, h, X, e0, e1, small, prime, chi):
    """Sieve pv*s+h by possible factors of t, leaving e itself."""
    m = p*v
    first = (5*X)//(8*m)+1
    last = (7*X)//(8*m)
    rem = np.arange(first, last+1, dtype=np.int64)*m+h
    for q in small:
        if q > (m*last+h)//(e0+1):
            break
        if m % q == 0:
            continue
        j = (-h*inverse(m % q, q)-first) % q
        for i in range(j, len(rem), q):
            while rem[i] % q == 0:
                rem[i] //= q
    total = legal = 0
    pair = mixed = twist = 0.j
    classes = np.zeros(MOD, dtype=np.int64)
    for i, e in enumerate(rem):
        if not (e0 < e <= e1 and prime[e]):
            continue
        s = first+i
        n = v*s
        total += 1
        classes[s % MOD] += 1
        if gcd(n, MOD) == 1 and gcd(p*n+h, MOD) == 1:
            legal += 1
            pair += chi[v % MOD]*chi[e % MOD].conjugate()
            mixed += chi[n % MOD]*chi[e % MOD].conjugate()
            twist += chi[n % MOD]
    return total, legal, pair, mixed, twist, classes


def experiment(P, h):
    X = P*P
    v0, v1, e0, e1 = ranges(P)
    primes = np.array(primes_through(e1), dtype=np.int64)
    prime = np.zeros(e1+1, dtype=np.bool_)
    prime[primes] = True
    small = primes[primes <= X//e0+1]
    ps = primes[(2*primes > P) & (4*primes <= 3*P)]
    vs = primes[(primes > max(5, v0)) & (primes <= v1)]
    es = primes[primes > e0]
    chi = character(0, 2, 2)
    harmonic = (1./es).sum()
    e_phase = (chi[es % MOD].conjugate()/es).sum()
    # N, legal, main, total error, class error, legal error, three twists, pair error.
    sums = np.zeros(10)
    combined = 0.j
    for p in ps:
        for v in vs:
            total, legal, pair, mixed, twist, classes = count(
                p, v, h, X, e0, e1, small, prime, chi)
            length = X/(4.*p*v)
            main = length*harmonic
            pred = .1*length*chi[v % MOD]*e_phase
            sums += [total, legal, main, abs(total-main),
                     abs(classes-main/MOD).sum(), abs(legal-.1*main),
                     abs(pair), abs(mixed), abs(twist), abs(pair-pred)]
            combined += pair
    N, legal, main = sums[:3]
    return [P, ("CP" if h == 2 else "PC"), len(ps), len(vs), len(es), int(N), int(legal),
            f"{main:.8f}", *(f"{v:.10f}" for v in
                             [sums[3]/main, sums[4]/main, *sums[5:]/(.1*main),
                              abs(combined)/(.1*main)])]


if __name__ == "__main__":
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(["P", "side", "rows", "v_count", "e_count", "count", "legal", "main",
                     "abs_count_error", "abs_class_error", "abs_legal_error",
                     "abs_ve", "abs_ne", "abs_n", "abs_ve_error", "pooled_ve"])
    for P in (3163, 9973, 31607, 100003, 200003):
        for h in (2, -2):
            writer.writerow(experiment(P, h))
            sys.stdout.flush()
