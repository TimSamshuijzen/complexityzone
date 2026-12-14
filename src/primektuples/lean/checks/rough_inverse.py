"""Complementary divisor sums on the arithmetic sample in ROUGH_INVERSE.md."""
import csv
from math import exp, log, sqrt
import sys

import numpy as np

from central_divisors import least_factors, power_floor


# Both exponents are numerators over 1000.
TIERS = ((500, 599), (510, 595), (520, 591), (532, 587),
         (550, 579), (560, 575), (571, 571))


def complement(m, cutoff, spf):
    """Return mu(m) and G(m). Repeated factors disqualify the member."""
    ds = [(1, 1)]
    u = m
    sign = 1
    while u > 1:
        p = int(spf[u]) or u
        u //= p
        if u % p == 0:
            return 0, 0.
        sign = -sign
        ds += [(p*d, -s) for d, s in ds if p*d*cutoff < m]
    return sign, -sum(s*log(d) for d, s in ds)


def sample(x, spf=None, y=None, numerator=571):
    if x < 10:
        raise ValueError("use x >= 10")
    if spf is None:
        spf = least_factors(2*x+2)
    if y is None:
        y = int(exp(sqrt(log(x))))
    if y < 2:
        raise ValueError("the two members must be odd")
    cutoff = power_floor(x, numerator, 1000)
    # A prime member gives G = 0. For a composite the entry is its least prime.
    left, right = spf[x+1:2*x+1], spf[x+3:2*x+3]
    starts = np.flatnonzero((left > y) & (right > y)) + x+1
    sums = {(i, j): [0, 0., 0.] for i in (-1, 1) for j in (-1, 1)}
    for n in starts:
        n = int(n)
        i, g = complement(n, cutoff, spf)
        j, h = complement(n+2, cutoff, spf)
        term = g*h
        if term:
            row = sums[i, j]
            row[0] += 1
            row[1] += term
            row[2] += abs(term)
    return y, cutoff, sums


def output(writer, endpoints=(10**5, 10**6, 10**7)):
    writer.writerow("X,Y,cutoff,mu_left,mu_right,nonzero,signed,absolute".split(","))
    for x in endpoints:
        y, cutoff, sums = sample(x)
        for (i, j), (count, val, mass) in sums.items():
            writer.writerow([x, y, cutoff, i, j, count, f"{val:.12g}", f"{mass:.12g}"])


if __name__ == "__main__":
    output(csv.writer(sys.stdout, lineterminator="\n"))
