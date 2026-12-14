"""Partition the determinant sum for CENTRAL_DIVISORS.md on actual integers."""
from collections import defaultdict
import csv
from math import gcd, isqrt, log
import sys

import numpy as np

from survival import primes_through


# Numerators over 10000: smaller divisor, larger divisor, least prime factor.
TIERS = ((5000, 5380, 260), (5100, 5360, 180), (5200, 5340, 100),
         (5300, 5325, 17), (5320, 5320, 1))
SECTIONS = ("all", "square", "extra", "small_prime", "unequal_left", "both_high")


def power_floor(x, a, b=10000):
    """Integer comparison, including exact threshold hits."""
    f = gcd(a, b)
    a, b = a//f, b//f
    n = int(x**(a/b))
    target = x**a
    while n**b > target:
        n -= 1
    while (n+1)**b <= target:
        n += 1
    return n


def classify(d, e, p, q, tiers):
    if d > e:
        d, e, p, q = e, d, q, p
    if d > tiers[-1][0]:
        return "both_high"
    if e <= tiers[-1][0]:
        return "square"
    for upper, big, small in tiers:
        if d <= upper:
            if e <= big:
                return "extra"
            return "small_prime" if q <= small else "unequal_left"
    raise AssertionError("uncovered range")


def least_factors(limit):
    least = np.zeros(limit+1, dtype=np.int32)
    for p in reversed(primes_through(isqrt(limit))):
        least[p*p::p] = p
    return least


def divisors(n, spf, lower):
    """Signed weights at large proper divisors. Discard nonsquarefree inputs."""
    m = n
    ds = [(1, 1)]
    while m > 1:
        p = int(spf[m]) or m
        m //= p
        if m % p == 0:
            return []
        ds += [(p*d, -sign) for d, sign in ds]
    return [(d, sign*log(n//d)) for d, sign in ds if lower < d < n]


def run(x, depth):
    if x < 10 or depth < 2:
        raise ValueError("use x >= 10, depth >= 2")
    y, lower = power_floor(x, 1, depth), power_floor(x, 4900)
    tiers = [tuple(power_floor(x, a) for a in row) for row in TIERS]
    spf = least_factors(2*x+2)
    left, right = spf[x+1:2*x+1], spf[x+3:2*x+3]
    starts = np.flatnonzero((left > y) & (right > y)) + x+1
    stats = {name: [0, 0, 0., 0.] for name in SECTIONS}
    by_d, by_e = defaultdict(float), defaultdict(float)
    for start in starts:
        n = int(start)
        ds = divisors(n, spf, lower)
        if not ds:
            continue
        es = divisors(n+2, spf, lower)
        for d, w in ds:
            for e, v in es:
                name = classify(d, e, int(spf[n]), int(spf[n+2]), tiers)
                term = w*v
                for bucket in ("all", name):
                    row = stats[bucket]
                    row[0] += 1
                    row[1] += term > 0
                    row[2] += term
                    row[3] += abs(term)
                if name == "square":
                    by_d[d] += term
                    by_e[e] += term
    stats["square"].extend([sum(map(abs, by_d.values())), sum(map(abs, by_e.values()))])
    return stats


def output(writer, endpoints=(10**5, 10**6, 10**7)):
    writer.writerow("X,s,section,terms,positive,signed,absolute,row_abs,column_abs".split(","))
    for x in endpoints:
        for depth in (12, 8):
            for name, row in run(x, depth).items():
                writer.writerow([x, depth, name, *row[:2], *(f"{v:.12g}" for v in row[2:]),
                                 *([""]*(6-len(row)))])


if __name__ == "__main__":
    output(csv.writer(sys.stdout, lineterminator="\n"))
