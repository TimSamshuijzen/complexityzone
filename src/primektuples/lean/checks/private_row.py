"""One common row, disjoint column triples. The default has two private roots."""
from concurrent.futures import ThreadPoolExecutor
import csv
from itertools import combinations
import sys

import numpy as np
from numba import njit

from crossing_cells import weights
from cubic_lines import scales
from denominator_twists import allowed
from direction_moment import active_forms
from kloosterman_boxes import trace
from mobius_squares import geometry
from partial_triples import masks
from scalar_ratios import powers


def layout(K, *, anchor_pin=False):
    """Fold the two bijections from each private row pair to a private column pair."""
    if K < 6:
        raise ValueError("two disjoint column triples require K >= 6")
    cells, private, _ = geometry(K)
    pairs = list(combinations(range(K-1), 2))
    match = []
    h = K-1
    for a, b in pairs:
        for c, d in pairs:
            match.extend([(a*h+c, b*h+d), (a*h+d, b*h+c)])
    triples = np.array([[(z, *(k+(k >= z) for k in pair)) for pair in pairs]
                        for z in range(K)])
    edges, index = [], []
    n = len(pairs)
    for z in range(K*K):
        x, y = divmod(z, K)
        for w in range(z):
            u, v = divmod(w, K)
            if x == u or y == v or (K+x)*(K+v) == (K+u)*(K+y):
                continue
            rows = [(i, j, next(iter(common))) for i, a in enumerate(triples[x])
                    for j, b in enumerate(triples[u])
                    if len(common := set(a) & set(b)) == 1
                    and ((x in common or u in common) == anchor_pin)]
            cols = [(i, j) for i, a in enumerate(triples[y]) for j, b in enumerate(triples[v])
                    if set(a).isdisjoint(b)]
            edges.append((z, w))
            index.append([(i*n+c, j*n+d, r) for i, j, r in rows for c, d in cols])
    return cells, private, np.array(match), triples, np.array(edges), np.array(index)


@njit(nogil=True)
def contract(K, values, mass, test, edges, index, anchor_pin=False):
    """Keep the signs through scalar, shape and anchor sums at a fixed sample."""
    n, _, L, count, h = values.shape
    # Group both orientations having the same two triples.
    folded = (values[..., 0::2]+values[..., 1::2]).copy()
    f = np.ascontiguousarray(folded.transpose(0, 4, 1, 2, 3))
    tmp = np.empty((h//2, 2, L, count))
    marked = np.zeros(h//2, np.int64)
    classes = 4 if anchor_pin else 3
    signed = np.zeros((classes, L, K))
    for e in range(len(edges)):
        z, w = edges[e]
        for k in range(index.shape[1]):
            left, right, X = index[e, k]
            if marked[left] != e+1:
                marked[left] = e+1
                tmp[left, :, :, :] = 0.
                for a in range(count):
                    for b in range(count):
                        coeff = test[a, z, b, w]
                        if coeff:
                            for l in range(L):
                                tmp[left, 0, l, b] += coeff*f[z, left, 0, l, a]
                                tmp[left, 1, l, b] += coeff*f[z, left, 1, l, a]
            for l in range(L):
                small = mixed = left_big = right_big = big = 0.
                for b in range(count):
                    s, t = tmp[left, 0, l, b], tmp[left, 1, l, b]
                    u, v = f[w, right, 0, l, b], f[w, right, 1, l, b]
                    small += s*u
                    if anchor_pin:
                        left_big += t*u
                        right_big += s*v
                    else:
                        mixed += s*v+t*u
                    big += t*v
                signed[0, l, X] += small
                if anchor_pin:
                    # Classes 1 and 2 have only the anchor side or only the pinned side large.
                    signed[1, l, X] += left_big if X == z//K else right_big
                    signed[2, l, X] += right_big if X == z//K else left_big
                else:
                    signed[1, l, X] += mixed
                signed[classes-1, l, X] += big
    out = np.zeros((classes, K, 2))
    # Inversion of the band test gives the reverse order for free.
    for i in range(classes):
        for l in range(L):
            for X in range(K):
                t = 2*mass[l]*signed[i, l, X]
                out[i, X, 0] += t
                out[i, X, 1] += abs(t)
    return out


def calculate(K, p, workers=4, *, anchor_pin=False):
    g, f = powers(p), trace(p)
    law = [scales(p, K, g, int(t)) for t in g[:2]]
    forms = active_forms(K, p)
    sc, group = np.unique(forms[:, 0], return_inverse=True)
    group = group.ravel()
    cells, private, corners, _, edges, index_pairs = layout(K, anchor_pin=anchor_pin)
    signs = masks(K, p, g)[0]/3
    log = np.full(p, -1, dtype=int)
    log[g] = np.arange(p-1) % (p//2)
    x, y = np.indices((K, K)).reshape(2, -1)+K

    def evaluate(j):
        t = int(g[j])
        scale, mass = law[j % 2]
        labels = (t*y-t*t*x) % p
        values = weights(K, p, labels, forms, scale, f, cells, private, corners, group, len(sc))
        index = log[sc[:, None]*labels % p]
        test = signs[(index[None, None, :, :]-index[:, :, None, None]) % len(signs)]
        return contract(K, values, mass, test, edges, index_pairs, anchor_pin)

    js = [j for j, t in enumerate(map(int, g)) if allowed(p, K, -t*t % p, t)]
    result = evaluate(js[0])
    with ThreadPoolExecutor(max_workers=workers) as pool:
        for part in pool.map(evaluate, js[1:]):
            result += part
    result *= 256/K**12
    return len(forms), len(edges), index_pairs.shape[1], result


HEADER = "K,p,vectors,edges,patterns,large_count,X,signed_x256,abs_sample_x256"


def output(writer, cutoff=6, workers=4):
    writer.writerow(HEADER.split(","))
    for K, p in ((6, 1297), (7, 2437)):
        if K > cutoff:
            continue
        count, edges, patterns, result = calculate(K, p, workers)
        for i in range(3):
            for j, row in enumerate(result[i]):
                writer.writerow([K, p, count, edges, patterns, i, K+j,
                                 *(f"{v:.14g}" for v in row)])


if __name__ == "__main__":
    output(csv.writer(sys.stdout, lineterminator="\n"), int(sys.argv[1]) if len(sys.argv)>1 else 6)
