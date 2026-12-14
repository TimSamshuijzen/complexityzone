"""Exact triple perturbation and constants for DIVISOR_OBSTRUCTION.md."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations
from math import isqrt, log

from quarter_factors import integrate


def density(order=16):
    return 2/3*integrate(lambda x: log(.375/(.625-x))/(x*(1-x)), .25, .375, order)


def prime_flags(limit):
    bits = bytearray(b"\1")*(limit+1)
    bits[0:2] = b"\0\0"
    for p in range(2, isqrt(limit)+1):
        if bits[p]:
            bits[p*p::p] = b"\0"*((limit-p*p)//p+1)
    return bits


def perturbation(x, lo, hi, mod, residue, bits):
    """One finite interval (lo, hi], with residue on the member itself.

    Omit triples missing any required semiprime at this finite size.
    The asymptotic construction requires neither this guard nor scaling.
    """
    assert x <= lo < hi < len(bits)
    ps = [p for p in range(2, isqrt(x)+1) if bits[p] and x < p**4 and p**8 <= x**3]
    starts = range(lo + 1 + (residue-lo-1) % mod, hi+1, mod)
    primes = [n for n in starts if bits[n]]
    if not primes:
        return {}, 0, Fraction(0)
    semis = {p: [p*q for q in range(lo//p+1, hi//p+1) if bits[q] and p*q % mod == residue]
             for p in ps}
    triples = [t for t in combinations((p for p in ps if semis[p]), 3)
               if lo < (v := t[0]*t[1]*t[2]) <= hi and v % mod == residue]
    count = Counter(p for t in triples for p in t)
    weight = {a*b*c: Fraction(1) for a, b, c in triples}
    for p, k in count.items():
        weight.update(dict.fromkeys(semis[p], Fraction(-k, len(semis[p]))))
    weight.update(dict.fromkeys(primes, Fraction(2*len(triples), len(primes))))
    scale = max(Fraction(1), max(map(abs, weight.values())))
    return {n: v/scale for n, v in weight.items() if v}, len(triples), scale


def discrepancies(weight, limit):
    """All nonzero divisor discrepancies through the indicated level."""
    sums = defaultdict(Fraction)
    for n, w in weight.items():
        for d in range(1, min(isqrt(n), limit)+1):
            if n % d == 0:
                sums[d] += w
                if d*d < n and n//d <= limit:
                    sums[n//d] += w
    return {d: w for d, w in sums.items() if w}


if __name__ == "__main__":
    a = density()
    print(f"prime shift {a:.12g}, pair shift {a*a:.12g}")
    x, width = 10**6, 100000
    bits = prime_flags(x+width+2)
    for h in (0, 2):
        f, triples, scale = perturbation(x, x+h, x+width+h, 6, (5+h) % 6, bits)
        level = int(x**.625)
        errors = discrepancies(f, level)
        shift = sum(w for n, w in f.items() if bits[n])
        print(f"shift {h}, triples {triples}, scale {scale}, prime excess {shift}, "
              f"nonzero discrepancies through {level}: {len(errors)}")
