"""Signed overlaps and exact variances for random row and column restrictions.

Run python -B checks/rectangle_overlaps.py from the Lean directory.
"""
import csv
from itertools import combinations
from math import sqrt
import sys

import numpy as np

from kloosterman_boxes import sample, trace
from selected_rectangles import next_prime


def pairs(K):
    return np.array(list(combinations(range(K), 2)), dtype=int)


def rectangles(matrix):
    """Batched corner products indexed by two unordered pairs."""
    K = matrix.shape[-1]
    if K < 2 or matrix.shape[-2] != K:
        raise ValueError("use square grids with at least two rows")
    a, b = pairs(K).T
    rows = matrix[..., a, :]*matrix[..., b, :]
    return rows[..., a]*rows[..., b]


def incident(values, K):
    """In the last index sum over pairs containing a given vertex."""
    edges = pairs(K)
    lookup = np.array([np.flatnonzero((edges == i).any(axis=1)) for i in range(K)])
    return values[..., lookup].sum(axis=-1)


def energies(B, K):
    """Include the 4/K^4 normalization in each copy of the statistic."""
    if B.shape[-2:] != (len(pairs(K)),)*2:
        raise ValueError("incorrect pair counts")
    out = np.empty(B.shape[:-2]+(3, 3))
    for c, C in enumerate([B.sum(axis=-1, keepdims=True), incident(B, K), B]):
        D = C.swapaxes(-1, -2)
        for r, A in enumerate([D.sum(axis=-1, keepdims=True), incident(D, K), D]):
            out[..., r, c] = np.einsum("...ij,...ij->...", A, A)
    return out*(4/K**4)**2


def evaluate(P, t):
    """Evaluate the two-sided incidence polynomial, including the constant."""
    powers = np.array([1., t, t*t])
    return powers @ P @ powers


def mask_variance(P, probability):
    if not 0 < probability <= 1:
        raise ValueError("use a probability in (0,1]")
    terms = P.copy()
    terms[0, 0] = 0.
    return evaluate(terms, 1/probability-1)


def selected(K, h=2, block=512):
    """Return p, N, arithmetic mean per rectangle and mean of its incidence energies."""
    p = next_prime(K**4)
    if K < 3 or h % p == 0:
        raise ValueError("need a nonempty sample and a unit gap")
    weights = sample(p, K, h=h)
    n = sum(weights.values())
    u, v = np.array(list(weights), dtype=np.int64).T
    m = np.array(list(weights.values()))
    f, t = trace(p), np.arange(K, 2*K)
    mean = np.zeros((len(pairs(K)),)*2)
    P = np.zeros((3, 3))
    for start in range(0, len(m), block):
        s = slice(start, start+block)
        B = rectangles(f[(u[s, None, None]*t[:, None]+v[s, None, None]*t) % p])
        mean += np.einsum("b,bij->ij", m[s], B)
        P += np.einsum("b,bij->ij", m[s], energies(B, K))
    return p, n, mean/n, P/n


def profile(K, h=2):
    p, n, mean, P = selected(K, h=h)
    Q = energies(mean, K)
    signed = 4*mean.sum()/K**4
    first = P[1, 0]+P[0, 1]
    union = P[0, 0]-evaluate(P, -1)
    theta = 1/sqrt(K)
    values = (signed, np.sum(mean**2)/K**2, P[0, 0], first, union, evaluate(P, -1),
              K**2*mask_variance(P, theta), K**2*mask_variance(Q, theta))
    return [K, p, n, *(f"{value:.12g}" for value in values)]


if __name__ == "__main__":
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(["K", "p", "triples", "signed", "signed_energy_over_K_squared",
                     "second_moment", "one_label_incidence", "overlap", "disjoint",
                     "scaled_mask_variance_before", "scaled_mask_variance_after"])
    for K in range(3, 11):
        writer.writerow(profile(K))
