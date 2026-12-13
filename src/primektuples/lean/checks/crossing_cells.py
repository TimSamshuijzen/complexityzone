"""Physical cell overlaps of two signed shapes at gap two. Run from the Lean directory."""
from concurrent.futures import ThreadPoolExecutor
import csv
from pathlib import Path
import sys

import numpy as np
from numba import njit

from cubic_lines import scales
from denominator_twists import allowed
from direction_moment import active_forms
from kloosterman_boxes import trace
from mobius_squares import geometry, slot_masks
from partial_triples import masks
from scalar_ratios import powers


def layout(K):
    """Fold the two assignments of t,r to the same pair of private corners."""
    if K not in (4, 5, 6):
        raise ValueError("the dense disjoint matrices are for K = 4, 5, 6")
    cells, private, _ = geometry(K)
    corners = np.array([(i, j) for i in range(len(private)) for j in range(i)
                        if not ((private[i] >> j) & 1)])
    n = K*K
    occupied = np.empty((n, len(corners)), np.int64)
    for z in range(n):
        bits = np.left_shift(1, cells[z].astype(np.int64)).sum(axis=1)
        occupied[z] = (1 << z) | bits[corners[:, 0]] | bits[corners[:, 1]]
    x, y = np.divmod(np.arange(n), K)
    edges = [(z, w) for z in range(n) for w in range(z)
             if (K+x[z])*(K+y[w]) != (K+x[w])*(K+y[z])]
    # The first three selectors are a shared first crossing, a shared second
    # crossing, and both. Their union is taken by inclusion-exclusion.
    size = len(corners)
    disjoint = np.empty((len(edges), size, size))
    pins = np.zeros((n, n, 3, size))
    for k, (z, w) in enumerate(edges):
        disjoint[k] = (occupied[z, :, None] & occupied[w, None, :]) == 0
        if x[z] == x[w] or y[z] == y[w]:
            continue
        a, b = int(x[z]*K+y[w]), int(x[w]*K+y[z])
        for i, j in [(z, w), (w, z)]:
            p, q = (occupied[i] >> a) & 1, (occupied[i] >> b) & 1
            pins[i, j] = [p, q, p*q]
    return cells, private, corners, occupied, np.array(edges), disjoint, pins


@njit(nogil=True)
def weights(K, p, labels, forms, scale, f, cells, private, corners, group, count,
            threshold_power=1/18, totals_only=False):
    """Clean weights indexed by physical shape. Classify before combining vectors."""
    n, size = K*K, len(private)
    out = np.zeros((n, 2, len(scale), count, 1 if totals_only else len(corners)))
    seen = np.zeros(p, np.int64)
    blocks = np.zeros(p, np.int64)
    slots = np.empty((2, size, 8), np.int64)
    good = np.empty((2, size), np.bool_)
    extra = np.empty(size, np.int64)
    rect = np.empty((2, size))
    temp = np.empty(len(corners))
    threshold = K**threshold_power
    stamp = 0
    for b in range(len(forms)):
        ids = (forms[b].reshape(3, 1)*labels) % p
        factors = np.empty((len(scale), 2, n))
        for l in range(len(scale)):
            for i in range(n):
                base = f[scale[l]*ids[0, i] % p]
                for j in range(2):
                    factors[l, j, i] = base*f[scale[l]*ids[j+1, i] % p]
        for z in range(n):
            stamp = slot_masks(z, ids, cells, private, slots, good, extra, seen, blocks, stamp)
            for l in range(len(scale)):
                for j in range(2):
                    for i in range(size):
                        value = 0.
                        if good[j, i]:
                            value = factors[l, j, z]
                            for k in range(3):
                                value *= factors[l, j, cells[z, i, k]]
                        rect[j, i] = value
                total = 0.
                for h in range(len(corners)):
                    i, j = corners[h]
                    value = 0.
                    if not (extra[i] >> j) & 1:
                        value += rect[0, i]*rect[1, j]
                    if not (extra[j] >> i) & 1:
                        value += rect[0, j]*rect[1, i]
                    temp[h] = value/n
                    total += temp[h]
                if totals_only:
                    out[z, int(abs(total) > threshold), l, group[b], 0] += total
                else:
                    out[z, int(abs(total) > threshold), l, group[b]] += temp
    return out


@njit(nogil=True)
def split(K, values, mass, test, edges, disjoint, pins):
    """Accumulate unrestricted, crossing union and physically disjoint pairs."""
    n, _, L, count, h = values.shape
    totals = np.zeros((n, 2, L, count))
    for z in range(n):
        for i in range(2):
            for l in range(L):
                for a in range(count):
                    totals[z, i, l, a] = values[z, i, l, a].sum()
    out = np.zeros((2, 3, 3))
    for e in range(len(edges)):
        z, w = edges[e]
        kind = int(z//K == w//K or z % K == w % K)
        left = values[z].reshape(2*L*count, h)
        right = values[w].reshape(2*L*count, h)
        free = (left @ disjoint[e]).reshape(2, L, count, h)
        hits = (left @ pins[z, w].T).reshape(2, L, count, 3)
        other = (right @ pins[w, z].T).reshape(2, L, count, 3)
        for a in range(count):
            for b in range(count):
                f = test[a, z, b, w]
                if not f:
                    continue
                for l in range(L):
                    # The reverse order contributes equally by inversion.
                    factor = 2*mass[l]*f
                    for i in range(2):
                        for j in range(2):
                            u, v = hits[i, l, a], other[j, l, b]
                            out[kind, i+j, 0] += factor*totals[z, i, l, a]*totals[w, j, l, b]
                            out[kind, i+j, 1] += factor*(u[0]*v[0]+u[1]*v[1]-u[2]*v[2])
                            out[kind, i+j, 2] += factor*np.dot(free[i, l, a], values[w, j, l, b])
    return out


def calculate(K, p, workers=4):
    g, f = powers(p), trace(p)
    law = [scales(p, K, g, int(t)) for t in g[:2]]
    forms = active_forms(K, p)
    sc, group = np.unique(forms[:, 0], return_inverse=True)
    group = group.ravel()
    cells, private, corners, _, edges, disjoint, pins = layout(K)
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
        return split(K, values, mass, test, edges, disjoint, pins)

    js = [j for j, t in enumerate(map(int, g)) if allowed(p, K, -t*t % p, t)]
    result = evaluate(js[0])
    with ThreadPoolExecutor(max_workers=workers) as pool:
        for part in pool.map(evaluate, js[1:]):
            result += part
    result *= 256/K**12
    if K in (5, 6):
        archive = Path(__file__).with_name("anchor_tails_pairs.csv")
        with archive.open(newline="") as src:
            old = np.array([r["signed_x256"] for r in csv.DictReader(src)
                            if int(r["K"]) == K], float).reshape(3, 3)
        expected = [old[0, 0], old[0, 1:].sum()+old[1:, 0].sum(), old[1:, 1:].sum()]
        np.testing.assert_allclose(result[:, :, 0].sum(axis=0), expected, atol=1e-16)
    return len(forms), result


HEADER = ("K,p,vectors,lines,large_count,total_x256,crossings_x256,"
          "other_shared_x256,disjoint_x256")


def output(writer, cutoff=6, workers=4):
    writer.writerow(HEADER.split(","))
    for K, p in ((5, 631), (6, 1297)):
        if K > cutoff:
            continue
        vectors, result = calculate(K, p, workers)
        for j, label in enumerate(["separate", "common"]):
            for m, (total, both, free) in enumerate(result[j]):
                row = total, both, total-both-free, free
                writer.writerow([K, p, vectors, label, m, *(f"{v:.14g}" for v in row)])


if __name__ == "__main__":
    output(csv.writer(sys.stdout, lineterminator="\n"), int(sys.argv[1]) if len(sys.argv)>1 else 6)
