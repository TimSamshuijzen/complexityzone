"""Fixed-gap triangular sums. Run from the Lean directory."""
import csv
from itertools import product
from math import gcd
import sys

import numpy as np

from gap_averages import directions
from kloosterman_boxes import trace
from scalar_ratios import features
from selected_rectangles import next_prime


def sample(K):
    """A=2. Use an inner box and the two smallest b residues."""
    L = K*K//8
    B = [(m, n) for m in range(1, L+1) for n in range(1, L+1) if gcd(m, n) == 1]
    matrices = list(product((2, 3), (0, 1), (5, 7)))
    return B, matrices


def arguments(p, B, matrices):
    s = np.array([[a*m for a, b, c in matrices] for m, n in B]) % p
    t = np.array([[b*m+c*n for a, b, c in matrices] for m, n in B]) % p
    return s, t, (s != t) & (s != 0) & (t != 0)


def statistic(K, B, matrices, h=2):
    """Sum the norm, equal-matrix part and exact rectangle diagonal."""
    p = next_prime(K**4)
    if K < 3 or h % p == 0 or not B or not matrices:
        raise ValueError("use a nonempty sample and a unit gap")
    s, t, ok = arguments(p, B, matrices)
    indices = np.unique(np.r_[s[ok], t[ok]])
    if len(indices) == 0:
        return np.zeros(4)
    lookup = np.zeros(p, dtype=int)
    lookup[indices] = np.arange(len(indices))
    i, j = lookup[s], lookup[t]
    f, w = trace(p), 4/K**4
    totals = np.zeros(3)
    lines = 0
    for u, v, _ in directions(p, K):
        H = features(p, K, u, v, f, indices*(h % p) % p)
        gram = (H @ H.T)*w
        D = gram[i, j]*ok
        sq = H*H
        diag = (sq @ sq.T)[i, j]*ok*w*w
        totals += (D.sum(axis=1) @ D.sum(axis=1), (D*D).sum(), diag.sum())
        lines += 1
    main = w*(1-1/K)**2*ok.sum()
    return np.r_[totals/lines, main]


def classify(p, u, v, pair, T, S, R, Q):
    """Classify a term of the expanded square. No disjointness assumptions.

    Group the equal field arguments by their integer linear forms in m,n.
    An equality with nonproportional forms has priority over graph rank.
    """
    m, n = pair
    nodes = list(range(8))

    def root(i):
        while nodes[i] != i:
            i = nodes[i]
        return i

    seen = {}
    rank = 0
    for offset, (a, b, c), coords in [(0, T, R), (4, S, Q)]:
        s, t = a*m % p, (b*m+c*n) % p
        if not s or not t or s == t:
            return "excluded"
        for form, scale in [((a, 0), s), ((b, c), t)]:
            for i, j in product((0, 1), (2, 3)):
                value = scale*(u*coords[i]+v*coords[j]) % p
                for other, k, l in seen.get(value, []):
                    if (form[0]*other[1]-form[1]*other[0]) % p:
                        return "independent"
                    for x, y in [(i+offset, k), (j+offset, l)]:
                        if root(x) != root(y):
                            nodes[root(x)] = root(y)
                            rank += 1
                seen.setdefault(value, []).append((form, i+offset, j+offset))
    if T == S and R == Q:
        return "diagonal"
    return rank


def profile(K):
    B, matrices = sample(K)
    values = statistic(K, B, matrices)
    return [K, next_prime(K**4), len(B), len(matrices), *(f"{v:.12g}" for v in values)]


if __name__ == "__main__":
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(["K", "p", "pairs", "matrices", "total", "equal_matrix",
                     "equal_matrix_and_rectangle", "diagonal_prediction"])
    for K in range(3, 12):
        writer.writerow(profile(K))
