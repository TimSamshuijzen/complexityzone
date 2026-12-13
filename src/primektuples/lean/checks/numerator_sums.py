"""Numerator correlations and ordered disjoint products of the archived scores."""
import csv
from math import gcd, isqrt
import sys

import numpy as np

from rotation_scores import read
from scalar_ratios import powers


def fractions(K, p, band, mass):
    """Return (u,v,occupancy,orbit,deviation) once per partial band member."""
    J = isqrt(p)//2
    n = p//2
    log = np.full(p, -1, dtype=int)
    log[powers(p)] = np.arange(p-1) % n
    seen = np.zeros(n, dtype=bool)
    scores = (mass.mean(axis=0)-mass).ravel()
    counts = band.sum(axis=0)
    out = []
    for v in range(1, J+1):
        inv = pow(v, -1, p)
        for u in range(1, J+1):
            if max(u, v) <= K or gcd(u, v) != 1:
                continue
            k = log[u*inv % p]
            if seen[k]:
                raise ValueError("the height representatives must be unique")
            seen[k] = True
            r = k % (n//3)
            if counts[r] in (1, 2):
                out.append((u, v, counts[r], r, scores[k]))
    np.testing.assert_array_equal(seen, band.ravel())
    return out


def conflicts(rows, rule):
    """Keep the original fractions, including both terms on a two-member orbit."""
    if rule == "denominator":
        v = np.array([v for _, v, _, _, _ in rows])
        return v[:, None] == v
    if rule != "endpoints":
        raise ValueError(rule)
    by_orbit = {}
    for u, v, _, r, _ in rows:
        by_orbit.setdefault(r, set()).update((u, v))
    sets = [by_orbit[r] for _, _, _, r, _ in rows]
    return np.array([[not a.isdisjoint(b) for b in sets] for a in sets], dtype=bool)


def clique4(w, graph):
    """Weight of ordered four-cliques, allowing a repeated index at a loop."""
    total = 0.
    # Start with two vertices and use one more edge in their common neighborhood.
    for i, row in enumerate(graph):
        j = np.flatnonzero(row)
        z = graph[j] * (row*w)
        total += w[i] * (w[j] @ ((z @ graph)*z).sum(axis=1))
    return total


def moments(w, conflict):
    """Compare direct compatible tuples with independent connected graph sums."""
    C = np.asarray(conflict, dtype=bool)
    if C.shape != (len(w), len(w)) or not np.array_equal(C, C.T) or not C.diagonal().all():
        raise ValueError("conflict must be symmetric and reflexive")
    A = C.astype(float)
    H = (~C).astype(float)
    b = w @ A @ w
    d2 = w @ H @ w
    d4 = clique4(w, H)
    degree = A @ w
    common = (A*w) @ A
    triangles = ((common*A) @ w)
    t = 3*(w @ degree**2) - w @ triangles
    star = w @ degree**3
    path = (degree*w) @ A @ (degree*w)
    cycle = w @ common**2 @ w
    paw = (w*degree) @ triangles
    diamond = w @ (A*common**2) @ w
    q = -4*star - 12*path + 3*cycle + 12*paw - 6*diamond + clique4(w, A)
    return (w.sum(), w @ w, b-w @ w, b, t, q, d2, d4, 3*d2**2-d4, 2*w.sum()**4)


def output(writer):
    band, data = read()
    rows = fractions(6, 1297, band, 1.e9*data["distinct"])
    writer.writerow("K,p,occupancy,rule,fractions,S,diagonal,off_diagonal,B,T,Q,D2,D4,defect,twice_S4".split(","))
    for j in (1, 2, "both"):
        chosen = [r for r in rows if j == "both" or r[2] == j]
        w = np.array([r[-1] for r in chosen])
        for rule in ("denominator", "endpoints"):
            values = moments(w, conflicts(chosen, rule))
            writer.writerow([6, 1297, j, rule, len(w), *(f"{v:.12g}" for v in values)])


def one_member_matrix():
    band, data = read()
    a = np.zeros((18, 18))
    for u, v, j, _, s in fractions(6, 1297, band, 1.e9*data["distinct"]):
        if j == 1:
            a[u-1, v-1] = s
    return a


def trimmed(a, drop, both):
    """Drop the given one-based denominators, optionally on both axes."""
    keep = a.copy()
    keep[:, np.array(drop)-1] = 0.
    if both:
        keep[np.array(drop)-1, :] = 0.
    return np.count_nonzero(keep), keep.sum(), (keep.sum(axis=0)**2).sum()-(keep**2).sum()


def trim_output(writer):
    from itertools import combinations
    a = one_member_matrix()
    choice = sorted(np.argsort(-abs(a.sum(axis=0)))[:3]+1)
    writer.writerow("rule,removed,remaining,S,P2,choices,negative_S,negative_P2,min_S,max_S,min_P2,max_P2".split(","))
    for both in (False, True):
        sample = np.array([trimmed(a, c, both) for c in combinations(range(1, len(a)+1), 3)])
        n, s, p = trimmed(a, choice, both)
        x, y = sample[:, 1:].T
        writer.writerow(["endpoints" if both else "denominator", " ".join(map(str, choice)), n,
                         f"{s:.12g}", f"{p:.12g}", len(x), (x < 0).sum(), (y < 0).sum(),
                         *(f"{v:.12g}" for v in (min(x), max(x), min(y), max(y)))])


if __name__ == "__main__":
    writer = csv.writer(sys.stdout, lineterminator="\n")
    if sys.argv[1:] == ["--trim"]:
        trim_output(writer)
    elif not sys.argv[1:]:
        output(writer)
    else:
        raise SystemExit("usage: numerator_sums.py [--trim]")
