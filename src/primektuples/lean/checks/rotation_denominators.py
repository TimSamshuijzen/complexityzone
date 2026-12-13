"""The band-member differences by reduced denominator for the 30-input list."""
import csv
from math import gcd, isqrt
import sys

import numpy as np

from rotation_scores import read
from scalar_ratios import powers


def bins(K, p, band, mass):
    """Split a two-member score over its two fractions, keeping the orbit mean."""
    n = p//2
    J = isqrt(p)//2
    log = np.empty(p, dtype=int)
    log[powers(p)] = np.arange(p-1) % n
    found = np.zeros(n, dtype=bool)
    scores = (mass.mean(axis=0)-mass).ravel()
    counts = band.sum(axis=0)
    out = np.zeros((J, 2, 3))
    for v in range(1, J+1):
        inv = pow(v, -1, p)
        for u in range(1, J+1):
            if max(u, v) <= K or gcd(u, v) != 1:
                continue
            k = log[u*inv % p]
            if found[k]:
                raise ArithmeticError("two representatives of one quotient class")
            found[k] = True
            j = counts[k % (n//3)]
            if j in (1, 2):
                out[v-1, j-1] += (1, scores[k], abs(scores[k]))
    np.testing.assert_array_equal(found, band.ravel())
    return out


def output(writer):
    band, data = read()
    rows = bins(6, 1297, band, data["distinct"])
    writer.writerow("K,p,denominator,occupancy,fractions,signed_x256,absolute_x256".split(","))
    for v, row in enumerate(rows, 1):
        for j, (n, s, a) in enumerate(row, 1):
            writer.writerow([6, 1297, v, j, int(n), f"{s:.14g}", f"{a:.14g}"])


if __name__ == "__main__":
    output(csv.writer(sys.stdout, lineterminator="\n"))
