"""One common cell at h=2. Run from the Lean directory."""
import csv
from math import sqrt
import sys

import numpy as np

from fixed_triangles import sample
from gap_averages import directions
from kloosterman_boxes import trace
from rectangle_overlaps import pairs
from scalar_ratios import features
from selected_rectangles import next_prime


def one_cell_matrix(K):
    """The (pair,pair) matrix for sharing exactly one vertex."""
    a = pairs(K)
    z = np.zeros((len(a), K))
    z[np.arange(len(a))[:, None], a] = 1.
    return z @ z.T - 2*np.eye(len(a))


def one_cell_sum(H, W):
    """Apply the one-common-row and one-common-column tests separately."""
    n = len(W)
    return (W @ H.reshape(-1, n, n) @ W.T).reshape(H.shape)


def line_data(p, K, u, v, f, B, T, S, complete):
    """Return one line's signed terms, including the factor 16/K^8.

    The first row is fixed. Each column r of the optional table contains
    the contribution at the partner's second output r, before gap scaling.
    """
    if not B or T[0] != S[0] or not T[0] % p:
        raise ValueError("use a nonempty box and a common nonzero first row")
    m, n = np.asarray(B).T
    s = T[0]*m % p
    t = (T[1]*m+T[2]*n) % p
    r = (S[1]*m+S[2]*n) % p
    scalars = np.arange(p) if complete else np.unique(np.r_[s, t, r])
    I = np.zeros(p, dtype=int)
    I[scalars] = np.arange(len(scalars))
    H = features(p, K, u, v, f, 2*scalars % p)
    first = H[I[s]]
    x = first*H[I[t]]*((s != t) & (s != 0) & (t != 0))[:, None]
    y = first*H[I[r]]*((s != r) & (r != 0))[:, None]
    W = one_cell_matrix(K)
    correction = one_cell_sum(x, W)
    w = 16/K**8
    exact = w*np.sum(correction*y)
    # Cell counts use W+2 Id. Count edge and identical pairs repeatedly.
    counts = W+2*np.eye(len(W))
    weighted = w*np.sum(one_cell_sum(x, counts)*y)
    full = w*np.sum(x.sum(axis=1)*y.sum(axis=1))
    table = None
    if complete:
        table = w*((correction*first) @ H.T)
        table[:, 0] = 0.
        table[np.arange(len(s)), s] = 0.
        np.testing.assert_allclose(table[np.arange(len(s)), r].sum(), exact, atol=1e-11)
    return np.array([full, weighted, exact]), table


def row_stats(B, table):
    """Exact mean and variance over every second row, retaining same-direction terms."""
    p = table.shape[1]
    packets = {}
    r = np.arange(p)
    for (m, n), row in zip(B, table):
        if not m % p:
            raise ValueError("first coordinate must be a unit")
        direction = n*pow(int(m), -1, p) % p
        if direction not in packets:
            packets[direction] = np.zeros(p)
        packets[direction] += row[m*r % p]
    return table.mean(axis=1).sum(), sum(row.var() for row in packets.values())


def pencil(B, table, b, c):
    """Centered line means through (b,c). The line c fixed contributes zero."""
    p = table.shape[1]
    result = np.zeros(p)
    for (m, n), row in zip(B, table):
        slope = n*pow(int(m), -1, p) % p
        result[slope] += row[(b*m+c*n) % p]-row.mean()
    return result


def profile(K, complete, T=(2, 0, 5), S=(2, 1, 7)):
    if K < 3:
        raise ValueError("empty sample")
    p, B = next_prime(K**4), sample(K)[0]
    f, sums, lines = trace(p), np.zeros(3), 0
    table = np.zeros((len(B), p)) if complete else None
    line_var = 0.
    diag = off = 0.
    for u, v, _ in directions(p, K):
        terms, local = line_data(p, K, u, v, f, B, T, S, complete)
        sums += terms
        lines += 1
        if complete:
            table += local
            line_var += row_stats(B, local)[1]
            delta = pencil(B, local, *S[1:])
            squares = delta @ delta
            diag += squares
            off += delta.sum()**2 - squares
    extras = [""]*5
    if complete:
        mean, var = row_stats(B, table/lines)
        extras = [f"{v:.12g}" for v in (mean, sqrt(var), sqrt(line_var/lines),
                                        diag/lines, off/lines)]
    return [K, p, len(B), *(f"{v:.12g}" for v in sums/lines), *extras]


if __name__ == "__main__":
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(["K", "p", "pairs", "full_cross", "cell_weighted", "exact_one",
                     "row_mean", "row_sd", "rms_line_sd", "pencil_diag", "pencil_off"])
    for K in range(3, 11):
        writer.writerow(profile(K, K <= 7))
