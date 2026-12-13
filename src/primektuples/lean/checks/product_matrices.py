"""Two-sample Kloosterman products and one-coordinate restrictions.

Run python -B checks/product_matrices.py from the Lean directory.
"""
import csv
from math import gcd
import sys

import numpy as np

from gap_averages import denominators
from kloosterman_boxes import slopes, trace
from rectangle_overlaps import pairs
from selected_rectangles import next_prime


def arithmetic(K, h=2):
    """Keep distinct triples even when their coefficient pairs coincide."""
    p = next_prime(K**4)
    if K < 3 or h % p == 0:
        raise ValueError("use a nonempty sample and a unit gap")
    triples = np.array([(d, e, j) for d, e in denominators(p, K)
                        for j in range(1, K*K+1) if gcd(j, d*e) == 1])
    coeff = np.array([slopes(p, int(d), int(e), int(j), h=h) for d, e, j in triples])
    u, v = coeff.T
    t = np.arange(K, 2*K)
    matrices = trace(p)[(u[:, None, None]*t[:, None]+v[:, None, None]*t) % p]
    return p, triples, coeff, matrices


def repeated_mean(A):
    """Exact mean of the repeated part of T(A∘A') over independent draws."""
    n, K, _ = A.shape
    a = A**2
    rows = np.einsum("bxy,bxz->xyz", a, a)/n
    cols = np.einsum("bxy,bzy->yxz", a, a)/n
    both = (a*a).mean(axis=0)
    return ((rows**2).sum()+(cols**2).sum()-(both**2).sum())/K**4


def grouped_energies(triples, A, block=64):
    """Subset mask 1, 2, 4 requires equal d, e, j, respectively.

    E[mask] is normalized by N^2, so the mask 7 contribution includes
    the exact arithmetic diagonal. Process a few rectangles at a time.
    """
    n, K, _ = A.shape
    if n != len(triples) or block < 1:
        raise ValueError("use one matrix per triple and a positive block size")
    groups = {}
    for mask in range(1, 7):
        cols = [b for b in range(3) if mask & (1 << b)]
        key = triples[:, cols] @ (2*K*K+1)**np.arange(len(cols))
        order = np.argsort(key, kind="stable")
        groups[mask] = (order, np.r_[0, 1+np.flatnonzero(np.diff(key[order]))])
    R = np.array([(x, X, y, Y) for x, X in pairs(K) for y, Y in pairs(K)])
    E = np.zeros(8)
    for start in range(0, len(R), block):
        x, X, y, Y = R[start:start+block].T
        B = A[:, x, y]*A[:, x, Y]*A[:, X, y]*A[:, X, Y]
        E[0] += np.sum(B.sum(axis=0)**2)
        E[7] += np.sum(B*B)
        for mask, (order, first) in groups.items():
            sums = np.add.reduceat(B[order], first, axis=0)
            E[mask] += np.sum(sums*sums)
    return E*(4/K**4/n**2)


def disjoint(E):
    """Exclude any equality between corresponding arithmetic coordinates."""
    return sum((-1)**mask.bit_count()*value for mask, value in enumerate(E))


def profile(K, h=2):
    p, triples, _, A = arithmetic(K, h)
    n = len(triples)
    E = grouped_energies(triples, A)
    # Multiply by N/J to replace N^2 in grouped sums by NJ.
    values = (repeated_mean(A), E[0], E[7], disjoint(E), *(E[[6, 5, 3]]*n/(K*K)))
    return [K, p, n, *(f"{value:.12g}" for value in values)]


if __name__ == "__main__":
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(["K", "p", "N", "mean_repeated", "mean_distinct", "triple_diagonal",
                     "no_equal_coordinate", "vary_d", "vary_e", "vary_j"])
    for K in range(3, 10):
        writer.writerow(profile(K))
