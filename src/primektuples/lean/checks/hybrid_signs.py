"""One ramp and one complementary weight at gap two."""
import csv
from math import factorial, isqrt, log, pi, prod
import sys

import numpy as np
from numba import njit

from complement import unitary_score
from even_pairs import factor_segment
from survival import primes_through
from three_or_more import ramp_values


def coefficient(r):
    if r < 3 or r % 2 == 0:
        return 0.
    return (-1)**((r+1)//2)*pi**(r-1)/factorial(r)


@njit
def accumulate(first, size, factors, w, out):
    work = np.empty(1 << 10, dtype=np.int64)
    for i in range(len(size)-1):
        a, b = size[i], size[i+1]
        if a < 3 or b == 0 or (b > 1 and b % 2):
            continue
        n = first+2*i+2
        h = 1. if b == 1 else unitary_score(n, factors[i+1], b, work)
        u = -w[i, 0]
        out[a, 0] += u*h
        out[a, 1] += abs(u)*h
        out[a, 2] += abs(u*h)
        out[a, 3] += u*(b == 1)


def experiment(x, width=.001, segment=131072):
    if not (3 <= x <= 10**10 and 0 < width < .5):
        raise ValueError("use endpoints from 3 to 10^10 and width in (0,1/2)")
    primes = np.array(primes_through(isqrt(x+2)), dtype=np.int64)
    out = np.zeros((11, 4))
    for first in range(3, x+1, 2*segment):
        count = min(segment, (x-first)//2+1)
        size, factors = factor_segment(first, count+1, primes)
        w = ramp_values(first, size, factors, np.array([width]))
        accumulate(first, size, factors, w, out)
    return out


def output(writer, endpoints=(10**5, 10**6, 10**7, 10**8)):
    singular = 2*prod(1-1/(p-1)**2 for p in primes_through(10**6)[1:])
    writer.writerow("x,width,r,BH,absB_H,absBH,BP,twice_J".split(","))
    for x in endpoints:
        out = experiment(x)/(singular*x/log(x)**2)
        for r in range(3, len(out)):
            if np.any(out[r]):
                writer.writerow([x, .001, r, *(f"{v:.11g}" for v in out[r]),
                                 f"{2*coefficient(r):.11g}"])
        writer.writerow([x, .001, "all", *(f"{v:.11g}" for v in out.sum(axis=0)), 2])


if __name__ == "__main__":
    output(csv.writer(sys.stdout, lineterminator="\n"))
