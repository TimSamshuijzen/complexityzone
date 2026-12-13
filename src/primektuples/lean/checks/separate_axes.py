"""Exact separation of all six rows and all six columns on the gap-two sample."""
from concurrent.futures import ThreadPoolExecutor
import csv
from itertools import combinations, product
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
from private_row import contract
from scalar_ratios import powers


def layout(K, *, parallel=False):
    """Fold private assignments as in private_row.contract. The third index is unused."""
    if K < 6:
        raise ValueError("separation requires at least six coordinates on each axis")
    cells, private, _ = geometry(K)
    h = K-1
    pairs = list(combinations(range(h), 2))
    match = []
    for (a, b), (c, d) in product(pairs, repeat=2):
        match.extend([(a*h+c, b*h+d), (a*h+d, b*h+c)])
    triples = [[{x, *(j+(j >= x) for j in pair)} for pair in pairs] for x in range(K)]
    disjoint = {(x, u): [(i, j) for i, a in enumerate(triples[x]) for j, b in
                         enumerate(triples[u]) if a.isdisjoint(b)]
                for x, u in product(range(K), repeat=2)}
    n = len(pairs)
    edges, index, all_edges = [], [], []
    for z in range(K*K):
        x, y = divmod(z, K)
        for w in range(z):
            u, v = divmod(w, K)
            if ((K+x)*(K+v) == (K+u)*(K+y)) != parallel:
                continue
            all_edges.append((z, w))
            if x == u or y == v:
                continue
            edges.append((z, w))
            index.append([(i*n+c, j*n+d, 0) for i, j in disjoint[x, u]
                          for c, d in disjoint[y, v]])
    return cells, private, np.array(match), np.array(edges), np.array(index), np.array(all_edges)


@njit(nogil=True)
def unrestricted(values, mass, test, edges):
    """Sum without coordinate restrictions, grouping by the number of large anchors."""
    n, _, L, count, h = values.shape
    totals = np.empty((n, 2, L, count))
    for z in range(n):
        for i in range(2):
            for l in range(L):
                for a in range(count):
                    totals[z, i, l, a] = values[z, i, l, a].sum()
    out = np.zeros(3)
    for k in range(len(edges)):
        z, w = edges[k]
        for a in range(count):
            for b in range(count):
                f = test[a, z, b, w]
                if f:
                    for l in range(L):
                        for i in range(2):
                            for j in range(2):
                                out[i+j] += (2*mass[l]*f*totals[z, i, l, a]*totals[w, j, l, b])
    return out


def calculate(K, p, workers=4):
    g, f = powers(p), trace(p)
    law = [scales(p, K, g, int(t)) for t in g[:2]]
    forms = active_forms(K, p)
    sc, group = np.unique(forms[:, 0], return_inverse=True)
    group = group.ravel()
    cells, private, corners, edges, index_pairs, all_edges = layout(K)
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
        total = unrestricted(values, mass, test, all_edges)
        sep = contract(K, values, mass, test, edges, index_pairs)[:, 0, :]
        return np.column_stack((total, total-sep[:, 0], sep))

    js = [j for j, t in enumerate(map(int, g)) if allowed(p, K, -t*t % p, t)]
    result = evaluate(js[0])
    with ThreadPoolExecutor(max_workers=workers) as pool:
        for part in pool.map(evaluate, js[1:]):
            result += part
    result *= 256/K**12
    return len(forms), len(edges), index_pairs.shape[1], result


def output(writer, cutoff=6, workers=4):
    writer.writerow("K,p,vectors,edges,patterns,large_count,total_x256,overlap_x256,separate_x256,abs_sample_separate_x256".split(","))
    for K, p in ((6, 1297), (7, 2437)):
        if K <= cutoff:
            count, edges, n, result = calculate(K, p, workers)
            for i, row in enumerate(result):
                writer.writerow([K, p, count, edges, n, i, *(f"{v:.14g}" for v in row)])


if __name__ == "__main__":
    output(csv.writer(sys.stdout, lineterminator="\n"), int(sys.argv[1]) if len(sys.argv)>1 else 6)
