"""Clean first anchor times a prescribed strip and the other free rectangle."""
from concurrent.futures import ThreadPoolExecutor
import csv
import sys

import numpy as np
from numba import njit

from crossing_cells import weights
from cubic_lines import scales
from denominator_twists import allowed
from direction_moment import active_forms
from kloosterman_boxes import trace
from partial_triples import masks
from private_row import layout
from scalar_ratios import powers


STAGES = ("all", "anchor", "rectangle", "edge", "band")


@njit(nogil=True)
def pinned(K, p, labels, forms, scale, f, group, count):
    """Sum both choices of pinned role, keeping the anchor row on the opposite side."""
    out = np.zeros((K, K*K, 4, len(scale), count))
    M = np.empty((2, K, K))
    G = np.empty_like(M)
    V = np.empty_like(M)
    low, high, free = K**(-0.41), K**(-0.12), K**0.28
    for l in range(len(scale)):
        scaled = (scale[l]*labels) % p
        for b in range(len(forms)):
            for j in range(2):
                for a in range(K):
                    for y in range(K):
                        u = scaled[a*K+y]
                        M[j, a, y] = f[u*forms[b, 0] % p]*f[u*forms[b, j+1] % p]
                for a in range(K):
                    for x in range(K):
                        total = 0.
                        for c in range(K):
                            total += M[j, a, c]*M[j, x, c]
                        G[j, a, x] = total/K
                    for y in range(K):
                        v = 0.
                        for x in range(K):
                            if a != x:
                                side = M[j, a, y]*M[j, x, y]
                                v += side*(G[j, a, x]-side/K)
                        V[j, a, y] = v
            for x in range(K):
                for a in range(K):
                    if x == a:
                        continue
                    for y in range(K):
                        for j in range(2):
                            side = M[j, a, y]*M[j, x, y]
                            edge = G[j, a, x]
                            v = V[1-j, a, y]
                            val = side*(edge-side/K)*v
                            out[x, a*K+y, 0, l, group[b]] += val
                            if abs(v) > free:
                                out[x, a*K+y, 1, l, group[b]] += val
                                if abs(edge) > low:
                                    out[x, a*K+y, 2, l, group[b]] += val
                                    if abs(edge) < high:
                                        out[x, a*K+y, 3, l, group[b]] += val
    return out


@njit(nogil=True)
def compare(K, edges, left, right, test, mass):
    m, L = test.shape[0], len(mass)
    signed = np.zeros((5, L, K))
    for e in range(len(edges)):
        for orient in range(2):
            z, w = edges[e, orient], edges[e, 1-orient]
            x = z//K
            for a in range(m):
                for b in range(m):
                    coeff = test[a, z, b, w]
                    if coeff == 0:
                        continue
                    for l in range(L):
                        large = coeff*left[z, 1, l, a, 0]
                        full = coeff*left[z, 0, l, a, 0]+large
                        signed[0, l, x] += full*right[x, w, 0, l, b]
                        if large != 0:
                            for i in range(4):
                                signed[i+1, l, x] += large*right[x, w, i, l, b]
    out = np.zeros((5, 2))
    for i in range(5):
        for l in range(L):
            for x in range(K):
                # Include the reversed anchor/pinned ordering by inversion of F.
                v = 2*mass[l]*signed[i, l, x]
                out[i, 0] += v
                out[i, 1] += abs(v)
    return out


def calculate(K, p, workers=4):
    g, f = powers(p), trace(p)
    law = [scales(p, K, g, int(t)) for t in g[:2]]
    forms = active_forms(K, p)
    sc, group = np.unique(forms[:, 0], return_inverse=True)
    group = group.ravel()
    cells, private, corners, _, edges, _ = layout(K, anchor_pin=True)
    signs = masks(K, p, g)[0]/3
    log = np.full(p, -1, dtype=int)
    log[g] = np.arange(p-1) % (p//2)
    x, y = np.indices((K, K)).reshape(2, -1)+K

    def evaluate(j):
        t = int(g[j])
        scale, mass = law[j % 2]
        labels = (t*y-t*t*x) % p
        values = weights(K, p, labels, forms, scale, f, cells, private, corners, group, len(sc),
                         threshold_power=0.74, totals_only=True)
        other = pinned(K, p, labels, forms, scale, f, group, len(sc))
        index = log[sc[:, None]*labels % p]
        test = signs[(index[None, None, :, :]-index[:, :, None, None]) % len(signs)]
        return compare(K, edges, values, other, test, mass)

    js = [j for j, t in enumerate(map(int, g)) if allowed(p, K, -t*t % p, t)]
    result = evaluate(js[0])
    with ThreadPoolExecutor(max_workers=workers) as pool:
        for part in pool.map(evaluate, js[1:]):
            result += part
    result *= 256/K**12
    return len(forms), result


def output(writer, cutoff=7, workers=4):
    writer.writerow("K,p,vectors,stage,signed_x256,abs_sample_x256".split(","))
    for K, p in ((6, 1297), (7, 2437)):
        if K <= cutoff:
            count, result = calculate(K, p, workers)
            for name, row in zip(STAGES, result):
                writer.writerow([K, p, count, name, *(f"{v:.14g}" for v in row)])


if __name__ == "__main__":
    output(csv.writer(sys.stdout, lineterminator="\n"), int(sys.argv[1]) if len(sys.argv)>1 else 7)
