"""Second moments of the signed part of a Kloosterman rectangle.

Run python -B checks/distinct_rectangles.py from the Lean directory.
"""
import csv
from math import sqrt
import sys

import numpy as np

from kloosterman_boxes import sample, trace, units
from selected_rectangles import split


def moments(q, K, block=8192):
    """Complete unit pairs in blocks, excluding repeats before squaring."""
    us = np.array(units(q), dtype=np.int64)
    t = np.arange(K, 2*K)
    f = trace(q)
    base = us[:, None]*t
    sums = np.zeros(3)
    for start in range(0, us.size**2, block):
        i = np.arange(start, min(start+block, us.size**2))
        matrix = f[(base[i//us.size, :, None] + base[i % us.size, None, :]) % q]
        total, rep, dist = split(matrix)
        sums += [(total**2).sum(), (rep**2).sum(), (dist**2).sum()]
    return sums


def profile(q, K):
    totals = moments(q, K)
    f = trace(q)
    t = np.arange(K, 2*K)
    counts = sample(q, K)
    n = sum(counts.values())
    first = sum(w*abs(split(f[(u*t[:, None]+v*t) % q])[2])
                for (u, v), w in counts.items())/n
    bound = sqrt(totals[2]*sum(w*w for w in counts.values()))/n
    return [K, q, n, *(f"{value/q**2:.12f}" for value in totals),
            f"{first:.12f}", f"{bound:.12f}"]


if __name__ == "__main__":
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(["K", "q", "triples", "total_second", "repeated_second",
                     "distinct_second", "selected_abs", "cauchy_bound"])
    for K, moduli in [(3, (77, 83)), (4, (257, 259)), (5, (629, 631)), (6, (1297, 1309))]:
        for q in moduli:
            writer.writerow(profile(q, K))
