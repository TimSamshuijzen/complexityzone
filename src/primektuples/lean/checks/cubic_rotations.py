"""Signed masses by cubic orbit for coordinate-separated shapes, with 30-input test."""
from concurrent.futures import ThreadPoolExecutor
import csv
from math import isqrt
import sys

import numpy as np
from numba import njit

from common_heights import heights
from cubic_lines import scales
from denominator_twists import allowed
from direction_moment import active_forms
from kloosterman_boxes import trace
from scalar_ratios import powers
from separate_axes import layout


@njit(nogil=True)
def shapes(K, p, labels, forms, scale, f, cells, corners, group, count):
    """Keep 4 assignments per vector and triple pair. A repeated first slot is merged."""
    n, h, m, L = K*K, len(corners)//2, 4*len(forms), len(scale)
    if m > 62:
        raise ValueError("the comparison mask holds 62 ordered shapes")
    keys = np.zeros((n, h, m, 15), np.int32)
    values = np.zeros((n, h, m, L))
    sums = np.zeros((n, h, count, L))
    seen = np.zeros(p, np.int32)
    stamp = 0
    for b in range(len(forms)):
        ids = (forms[b].reshape(3, 1)*labels) % p
        factors = np.empty((2, n, L))
        for j in range(2):
            for z in range(n):
                for l in range(L):
                    factors[j, z, l] = (f[scale[l]*ids[0, z] % p]*
                                        f[scale[l]*ids[j+1, z] % p])
        for z in range(n):
            rect = np.empty((2, cells.shape[1], L))
            for j in range(2):
                for a in range(cells.shape[1]):
                    for l in range(L):
                        v = factors[j, z, l]
                        for d in range(3):
                            v *= factors[j, cells[z, a, d], l]
                        rect[j, a, l] = v
            for i in range(h):
                for k in range(4):
                    a, c = corners[2*i+k//2]
                    if k % 2:
                        a, c = c, a
                    t = 4*b+k
                    r = keys[z, i, t]
                    r[0], r[1], r[2] = ids[0, z], ids[1, z], ids[2, z]
                    for d in range(3):
                        x, y = cells[z, a, d], cells[z, c, d]
                        r[3+d], r[6+d] = ids[0, x], ids[0, y]
                        r[9+d], r[12+d] = ids[1, x], ids[2, y]
                    stamp += 1
                    ok = True
                    for d in range(15):
                        if seen[r[d]] == stamp:
                            ok = False
                        seen[r[d]] = stamp
                    if not ok:
                        r[0] = 0
                        continue
                    for l in range(L):
                        value = rect[0, a, l]*rect[1, c, l]/n
                        values[z, i, t, l] = value
                        sums[z, i, group[b], l] += value
    return keys, values, sums


@njit(nogil=True)
def contract(p, edges, index, logs, group, mass, keys, values, sums):
    """Subtract the union of cross-slot coincidences once per ordered shape pair."""
    m, count, L = keys.shape[2], logs.shape[0], len(mass)
    out = np.zeros((2, p//2))
    hits = np.zeros(p, np.int64)
    bit_id = np.zeros(67, np.int64)
    for i in range(m):
        bit_id[(1 << i) % 67] = i
    for e in range(len(edges)):
        z, w = edges[e]
        total = np.zeros((count, count))
        overlap = np.zeros((count, count))
        for d in range(index.shape[1]):
            left, right = index[e, d, 0], index[e, d, 1]
            for a in range(count):
                for b in range(count):
                    val = 0.
                    for l in range(L):
                        val += mass[l]*sums[z, left, a, l]*sums[w, right, b, l]
                    total[a, b] += val
            r = keys[w, right]
            for b in range(m):
                if r[b, 0]:
                    for j in range(15):
                        hits[r[b, j]] |= 1 << b
            for a in range(m):
                row = keys[z, left, a]
                if not row[0]:
                    continue
                mask = 0
                for j in range(15):
                    mask |= hits[row[j]]
                while mask:
                    bit = mask & -mask
                    b = bit_id[bit % 67]
                    val = 0.
                    for l in range(L):
                        val += mass[l]*values[z, left, a, l]*values[w, right, b, l]
                    overlap[group[a//4], group[b//4]] += val
                    mask -= bit
            for b in range(m):
                if r[b, 0]:
                    for j in range(15):
                        hits[r[b, j]] = 0
        for a in range(count):
            for b in range(count):
                k = (logs[b, w]-logs[a, z]) % (p//2)
                for j in range(2):
                    val = total[a, b] if j == 0 else total[a, b]-overlap[a, b]
                    out[j, k] += val
                    out[j, (-k) % (p//2)] += val
    return out


def calculate(K=6, p=1297, workers=4, *, parallel=False):
    g, f = powers(p), trace(p)
    law = [scales(p, K, g, int(t)) for t in g[:2]]
    forms = active_forms(K, p)
    sc, group = np.unique(forms[:, 0], return_inverse=True)
    group = group.ravel()
    cells, _, corners, edges, index, _ = layout(K, parallel=parallel)
    log = np.full(p, -1, dtype=int)
    log[g] = np.arange(p-1) % (p//2)
    x, y = np.indices((K, K)).reshape(2, -1)+K

    def evaluate(j):
        t = int(g[j])
        scale, mass = law[j % 2]
        labels = (t*y-t*t*x) % p
        data = shapes(K, p, labels, forms, scale, f, cells, corners, group, len(sc))
        logs = log[sc[:, None]*labels % p]
        return contract(p, edges, index, logs, group, mass, *data)

    js = [j for j, t in enumerate(map(int, g)) if allowed(p, K, -t*t % p, t)]
    result = evaluate(js[0])
    with ThreadPoolExecutor(max_workers=workers) as pool:
        for i, part in enumerate(pool.map(evaluate, js[1:]), 2):
            result += part
            if i % 200 == 0:
                print(f"{i}/{len(js)} directions", file=sys.stderr, flush=True)
    return g, result*(256/K**12)


def output(writer, *, parallel=False):
    K, p = 6, 1297
    g, data = calculate(K, p, parallel=parallel)
    n = p//2
    h = heights(p)[g[:n]]
    selected = (K < h) & (h <= isqrt(p)//2)
    writer.writerow("K,p,orbit,index,unit,height,band,axes_x256,distinct_x256".split(","))
    for i in range(n):
        writer.writerow([K, p, i % (n//3), i, g[i], h[i], int(selected[i]),
                         *(f"{v:.16g}" for v in data[:, i])])


if __name__ == "__main__":
    if sys.argv[1:] not in ([], ["--parallel"]):
        raise SystemExit("usage: cubic_rotations.py [--parallel]")
    output(csv.writer(sys.stdout, lineterminator="\n"), parallel=bool(sys.argv[1:]))
