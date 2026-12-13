"""Reciprocal sections for two Kloosterman rectangles at small primes.

Run python -B checks/reciprocal_sections.py from the Lean directory.
"""
import csv
from itertools import combinations
import sys

import numpy as np

from kloosterman_boxes import trace


def corners(x, y):
    return [(x[i], y[j]) for b in (0, 2)
            for i in (b, b+1) for j in (b, b+1)]


def coincidences(p, lines):
    return sum((a*d-b*c) % p == 0 for (a, b), (c, d) in combinations(lines, 2))


def complete(p, lines):
    """Include both axes, as required by additive orthogonality."""
    u = np.arange(p)
    value = np.ones((p, p))
    f = trace(p)
    for a, b in lines:
        value *= f[(a*u[:, None]+b*u) % p]
    return value.sum()


def section(p, lines, batch=32768):
    """Count U, Z and the two types of rational singular point of Z.

    Normalize one w to 1, solve two linear equations, test the reciprocal
    sum and then the projective critical point and Hessian conditions.
    """
    if len(lines) != 8:
        raise ValueError("two rectangles required")
    pair = next(((i, j) for i, j in combinations(range(8), 2)
                 if (lines[i][0]*lines[j][1]-lines[i][1]*lines[j][0]) % p), None)
    if pair is None:
        raise ValueError("rank must be two")
    order = [i for i in range(8) if i not in pair] + list(pair)
    a, b = np.array([lines[i] for i in order], dtype=np.int64).T % p
    det = int(a[6]*b[7]-a[7]*b[6]) % p
    inv = np.array([0]+[pow(i, -1, p) for i in range(1, p)])
    adj = np.array([[b[7], -a[7]], [-b[6], a[6]]])
    solve = adj*inv[det] % p
    linear = np.stack((a, b))
    size = (p-1)**5
    count = points = nodes = worse = 0
    for start in range(0, size, batch):
        codes = np.arange(start, min(start+batch, size))
        w = np.ones((8, len(codes)), dtype=np.int64)
        for i in range(1, 6):
            codes, digit = np.divmod(codes, p-1)
            w[i] = digit+1
        w[6:] = (-solve @ (linear[:, :6] @ w[:6])) % p
        w = w[:, (w[6:] != 0).all(axis=0)]
        count += w.shape[1]
        r = inv[w]
        in_section = r.sum(axis=0) % p == 0
        points += int(in_section.sum())
        w = w[:, in_section]
        squares = r[:, in_section]**2 % p
        uv = solve.T @ squares[6:] % p
        singular = ((linear.T @ uv - squares) % p == 0).all(axis=0)
        # L diag(w^3) L^T has rank at most one at a critical point.
        entries = np.stack((a*a, a*b, b*b)) @ (w[:, singular]**3) % p
        degenerate = (entries == 0).all(axis=0)
        nodes += int((~degenerate).sum())
        worse += int(degenerate.sum())
    return count, points, nodes, worse


def profile(p, x, y):
    lines = corners(x, y)
    count, points, nodes, worse = section(p, lines)
    direct = complete(p, lines)
    numerator = p*points-count
    if abs(direct*p*p-numerator) > 1e-6:
        raise ArithmeticError("orthogonality mismatch")
    return [p, *x, *y, coincidences(p, lines), count, points, nodes, worse,
            numerator, f"{direct:.10f}"]


EXAMPLES = [
    (7, (1, 2, 1, 2), (3, 5, 3, 5)),
    (11, (1, 2, 3, 4), (5, 6, 7, 8)),
    (11, (2, 7, 5, 8), (1, 7, 2, 3)),
    (11, (8, 10, 1, 3), (2, 10, 6, 8)),
    (11, (8, 6, 3, 4), (1, 3, 5, 4)),
    (13, (1, 2, 3, 4), (5, 6, 7, 8)),
    (13, (11, 7, 1, 3), (11, 4, 12, 6)),
    (13, (5, 11, 7, 6), (11, 8, 3, 1)),
    (17, (9, 8, 7, 11), (1, 15, 9, 16)),
]


if __name__ == "__main__":
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(["p", "x1", "x2", "x3", "x4", "y1", "y2", "y3", "y4",
                     "proportional_pairs", "U", "Z", "nodes", "worse",
                     "pZ_minus_U", "direct"])
    for args in EXAMPLES:
        writer.writerow(profile(*args))
