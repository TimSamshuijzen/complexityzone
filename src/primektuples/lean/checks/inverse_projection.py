"""Finite check of INVERSE_PROJECTION.md.  Run with Python and NumPy."""
import argparse
from fractions import Fraction
from itertools import combinations
from math import gcd, isqrt, log, prod

import numpy as np

from correlation_flow import cutoff_index
from survival import primes_through


def check_largest(D, z, m):
    """Equation (11) with the largest old prime separated, on unit anchors."""
    q, smaller = D[-1], D[:-1]
    answer = Fraction(0)
    for j in range(len(smaller)+1):
        for factors in combinations(smaller, j):
            b = prod(factors)
            phi = prod(t-1 for t in factors)
            db = int(m % b == 0) - Fraction(1, phi)
            dbq = int(m % (b*q) == 0) - Fraction(1, (q-1)*phi)
            answer += (-1)**j * phi * (db - (q-1)*dbq)
    assert answer/prod(t-2 for t in D) == prod(z[t] for t in D)


def split(X, v, block=1_000_000, exact=False):
    """Unnormalized (full, projected, one active, two active), with S(sqrt X)."""
    if X < 9 or v < 2 or block < 1:
        raise ValueError("need X >= 9, v >= 2, and block >= 1")
    ps = primes_through(isqrt(X))
    stop = len(ps)
    cut = max(2, cutoff_index(ps, X, Fraction(v)))
    counts = np.zeros((3, stop+1), dtype=np.int64)
    eligible = final = single = double = 0
    for lo in range(0, X, block):
        size = min(block, X-lo)
        first = np.full(size+2, stop, dtype=np.int32)
        for i in reversed(range(stop)):
            p = ps[i]
            first[(-lo) % p::p] = i
        a, b = first[:size], first[2:]
        low, high = np.minimum(a, b), np.maximum(a, b)
        eligible += int(np.count_nonzero(low >= 2))
        final += int(np.count_nonzero(low == stop))
        one = (low >= cut) & (low < stop) & (high == stop)
        two = (low >= cut) & (high < stop)
        single += int(np.count_nonzero(one))
        double += int(np.count_nonzero(two))
        for end in (a, b):
            counts[0] += np.bincount(end, minlength=stop+1)
            counts[1] += np.bincount(end[one], minlength=stop+1)
            counts[2] += np.bincount(end[two], minlength=stop+1)

    num = Fraction if exact else float
    V = [num(1)]
    series = num(1)
    for p in ps:
        nu = 1 if p == 2 else 2
        V.append(V[-1] * num(p-nu)/(p-1))
        series *= num(p*(p-nu))/(p-1)**2
    reference = sum(int(counts[0, i])*V[i] for i in range(2, stop))
    w1, w2 = (sum(int(row[i])*V[i]/V[cut] for i in range(cut, stop))
              for row in counts[1:])
    early = eligible-final-single-double
    return (eligible-final-reference, early+w1+w2-reference,
            single-w1, double-w2), series


def check():
    """Compare the histogram to actual inverse residues and all subsets of old primes."""
    for X in (9, 25, 167, 289, 578, 625, 730, 15625):
        for v in (2, 3, 6, 8):
            (full, kept, one, two), _ = split(X, v, block=37, exact=True)
            assert full == kept+one+two
            ps = primes_through(isqrt(X))
            k = max(2, cutoff_index(ps, X, Fraction(v)))
            total = projected = Fraction(0)
            for i, p in enumerate(ps[2:], 2):
                P, W = prod(ps[:i]), prod(ps[:min(i, k)])
                inv = pow(p, -1, P)
                V = prod(Fraction(q-2, q-1) for q in ps[1:i])
                weight = prod(Fraction(q-2, q-1) for q in ps[k:i])
                for h in (0, 2):
                    for r in range(1, (X+h+p-1)//p):
                        if gcd(r, P) > 1:
                            continue
                        t = r+(2-2*h)*inv
                        d = int(gcd(t, P) == 1)
                        f = int(gcd(t, W) == 1)*weight
                        total += d-V
                        projected += f-V
                        if X <= 730:
                            z = {q: (-1 if t % q == 0 else Fraction(1, q-2))
                                 for q in ps[1:i]}
                            omitted = Fraction(0)
                            for j in range(1, len(z)+1):
                                for D in combinations(z, j):
                                    if D[-1]**v > X and D[-1] > 3:
                                        check_largest(D, z, p*r+2-2*h)
                                        omitted += prod(z[q] for q in D)
                            assert d-f == V*omitted
            assert (full, kept) == (total, projected)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("X", type=int, nargs="*")
    parser.add_argument("--v", type=Fraction, default=Fraction(6))
    args = parser.parse_args()
    check()
    print("Exact inverse, subset and largest-prime checks passed.")
    print("X  full  projected  one  two  remainder")
    for x in args.X:
        values, S = split(x, args.v)
        scale = S*x/log(x)**2
        print(x, *(f"{a/scale:+.7f}" for a in (*values, sum(values[2:]))))
