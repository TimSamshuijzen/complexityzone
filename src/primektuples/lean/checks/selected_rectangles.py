"""Separate repeated rows and columns on the arithmetic coefficient sample."""
import csv
from math import isqrt
import sys

import numpy as np

from kloosterman_boxes import rectangle, sample, trace


def next_prime(n):
    q = n+1
    while any(q % d == 0 for d in range(2, isqrt(q)+1)):
        q += 1
    return q


def split(matrix):
    """Return T, the repeated-row-or-column part and its signed complement."""
    total = rectangle(matrix)
    a = matrix**2
    repeated = ((a.sum(axis=-1)**2).sum(axis=-1) + (a.sum(axis=-2)**2).sum(axis=-1)
                - (a*a).sum(axis=(-2, -1)))/a.shape[-1]**4
    return total, repeated, total-repeated


def profile(K, block=2048):
    q = next_prime(K**4)
    counts = sample(q, K)
    u, v = np.array(list(counts), dtype=np.int64).T
    weights = np.array(list(counts.values()))
    f = trace(q)
    t = np.arange(K, 2*K)
    sums = np.zeros(4)
    for start in range(0, len(u), block):
        s = slice(start, start+block)
        matrix = f[(u[s, None, None]*t[:, None]+v[s, None, None]*t) % q]
        total, repeated, off = split(matrix)
        sums += (np.stack((total, repeated, off, total**4))*weights[s]).sum(axis=1)
    return [K, q, int(weights.sum()), int(weights.max()),
            *(f"{value/weights.sum():.12f}" for value in sums)]


if __name__ == "__main__":
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(["K", "q", "triples", "max_multiplicity", "mean_T",
                     "mean_repeated", "mean_distinct", "mean_fourth"])
    for K in range(3, 15):
        writer.writerow(profile(K))
