"""Tail events of individual normalized anchors. Run from the Lean directory."""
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


@njit(nogil=True)
def components(K, p, labels, forms, scale, f, cells, private, bits):
    """Strip off the common cell, sum private rows/columns, and restore the exact mask."""
    n, side = K*K, K-1
    size = side**2
    out = np.empty((len(scale), len(forms)*n, 14))
    ids = np.empty((3, n), np.int64)
    factors = np.empty((len(scale), 2, n))
    seen = np.zeros(p, np.int64)
    blocks = np.zeros(p, np.int64)
    slots = np.empty((2, size, 8), np.int64)
    good = np.empty((2, size), np.bool_)
    extra = np.empty(size, np.int64)
    strip = np.empty((2, size))
    row, col = np.empty((2, side)), np.empty((2, side))
    stamp = 0
    for b in range(len(forms)):
        for j in range(3):
            ids[j] = (forms[b, j]*labels) % p
        for l in range(len(scale)):
            for z in range(n):
                base = f[scale[l]*ids[0, z] % p]
                for j in range(2):
                    factors[l, j, z] = base*f[scale[l]*ids[j+1, z] % p]
        for z in range(n):
            stamp = slot_masks(z, ids, cells, private, slots, good, extra, seen, blocks, stamp)
            for l in range(len(scale)):
                dst = out[l, b*n+z]
                for j in range(2):
                    row[j, :] = 0.
                    col[j, :] = 0.
                    total = sq = 0.
                    for i in range(size):
                        value = 0.
                        if good[j, i]:
                            value = (factors[l, j, cells[z, i, 0]] *
                                     factors[l, j, cells[z, i, 1]] *
                                     factors[l, j, cells[z, i, 2]])
                        strip[j, i] = value
                        row[j, i//side] += value
                        col[j, i % side] += value
                        total += value
                        sq += value*value
                    rs = cs = 0.
                    for k in range(side):
                        rs += row[j, k]**2
                        cs += col[j, k]**2
                    dst[2+j] = total/K
                    dst[4+j] = max(rs, cs, sq)/n
                    dst[8+j] = (rs+cs+sq)/(3*n)
                    dst[10+j] = sq/n
                    sides = 0.
                    for k in range(side):
                        sides += (factors[l, j, cells[z, k, 0]]**2-1 +
                                  factors[l, j, cells[z, side*k, 1]]**2-1)
                    dst[12+j] = 1+sides/K
                overlap = cross = 0.
                for k in range(side):
                    overlap += row[0, k]*row[1, k]+col[0, k]*col[1, k]
                for i in range(size):
                    overlap -= strip[0, i]*strip[1, i]
                    mask = extra[i]
                    while mask:
                        bit = mask & -mask
                        cross += strip[0, i]*strip[1, bits[bit % 67]]
                        mask -= bit
                dst[1] = factors[l, 0, z]*factors[l, 1, z]
                dst[6] = overlap/n
                dst[7] = cross/n
                dst[0] = dst[1]*(dst[2]*dst[3]-dst[6]-dst[7])
    return out


@njit(nogil=True)
def summarize(K, parts, mass, group, count):
    """Take probabilities over scales and equally weighted active vector/cell indices."""
    n = K*K
    R, L2 = K**(1/18), K**(1/72)
    bins = np.zeros((3, len(mass), count*n))
    stats = np.zeros((11, 24))
    for l in range(len(mass)):
        w = mass[l]/parts.shape[1]
        for j in range(parts.shape[1]):
            v = parts[l, j]
            a, h = v[0], v[1]
            joint = v[2]**2 > L2*v[4] and v[3]**2 > L2*v[5]
            k = 0 if abs(a) <= R else 1+int(joint)
            idx = group[j//n]*n + j % n
            bins[k, l, idx] += a
            bucket = 3
            while bucket < 10 and abs(a) > 2.**(bucket-3):
                bucket += 1
            base = h*v[2]*v[3]
            for r in (k, bucket):
                stats[r, 0] += w
                stats[r, 1] += w*abs(a)
                stats[r, 2] += w*a*a
                stats[r, 3] += w*(abs(h) > 1)
                stats[r, 4] += w*h*h
                stats[r, 5] += w*joint
                stats[r, 6] += w*(a*base < 0)
                stats[r, 7] += w*abs(base)
                stats[r, 8] += w*abs(h*v[6])
                stats[r, 9] += w*abs(h*v[7])
                stats[r, 10] += w*(v[8]+v[9])/2
                stats[r, 11] += w*(abs(a) > 0 and abs(a-base) >= abs(a)/2)
                for k in range(2):
                    d, e = v[10+2*k], v[11+2*k]
                    m = 12+5*k
                    stats[r, m] += w*d
                    stats[r, m+1] += w*e
                    stats[r, m+2] += w*d*d
                    stats[r, m+3] += w*e*e
                    stats[r, m+4] += w*d*e
                stats[r, 22] += w*(v[10]-v[12])**2
                stats[r, 23] += w*(v[11]-v[13])**2
    return stats, bins


def calculate(K, p, workers=4):
    # The law of gamma at a direction depends only on the square class.
    g = powers(p)
    law = [scales(p, K, g, int(t)) for t in g[:2]]
    forms = active_forms(K, p)
    sc, group = np.unique(forms[:, 0], return_inverse=True)
    group = group.ravel()
    f = trace(p)
    cells, private, bits = geometry(K)
    signs = masks(K, p, g)[0]/3
    log = np.full(p, -1, dtype=int)
    log[g] = np.arange(p-1) % (p//2)
    q = np.arange(K, 2*K)
    x, y = np.repeat(q, K), np.tile(q, K)
    X, Y = np.tile(x, len(sc)), np.tile(y, len(sc))
    nonparallel = (X[:, None]*Y != Y[:, None]*X)

    def evaluate(j):
        t = int(g[j])
        if not allowed(p, K, -t*t % p, t):
            return None
        scale, mass = law[j % 2]
        labels = (t*y-t*t*x) % p
        parts = components(K, p, labels, forms, scale, f, cells, private, bits)
        stats, bins = summarize(K, parts, mass, group, len(sc))
        index = log[(sc[:, None]*labels % p).ravel()]
        test = signs[(index[None, :]-index[:, None]) % len(signs)]*nonparallel
        left = (bins.reshape(-1, len(index)) @ test).reshape(bins.shape)
        block = (left*mass[None, :, None]).reshape(3, -1) @ bins.reshape(3, -1).T
        return stats, block*(256/K**12), len(mass)

    stats, block = np.zeros((11, 24)), np.zeros((3, 3))
    draws = 0
    # Compile before the parallel loop. Each worker handles a whole direction.
    first = next(j for j, t in enumerate(map(int, g)) if allowed(p, K, -t*t % p, t))
    start_stats, start_block, draws = evaluate(first)
    stats += start_stats
    block += start_block
    with ThreadPoolExecutor(max_workers=workers) as pool:
        for result in pool.map(evaluate, range(first+1, p-1)):
            if result is not None:
                part, pair, length = result
                stats += part
                block += pair
                draws += length
    # All excluded grids have zero amplitude and contribute only to the zero bin.
    missing = 1-stats[:3, 0].sum()
    stats[0, 0] += missing
    stats[3, 0] += missing
    np.testing.assert_allclose(stats[:3].sum(axis=0), stats[3:].sum(axis=0), atol=1e-12)
    np.testing.assert_allclose(block, block.T, atol=1e-16)
    old = np.loadtxt(Path(__file__).with_name("partial_triples_by_det.csv"),
                     delimiter=",", skiprows=1)
    target = old[(old[:, 0] == K) & (old[:, 3] != 0), 6].sum()
    np.testing.assert_allclose(block.sum(), target, atol=1e-16)
    if K <= 6:
        old = np.loadtxt(Path(__file__).with_name("large_height_fibres.csv"),
                         delimiter=",", skiprows=1)
        np.testing.assert_allclose(block[0, 0], old[old[:, 0] == K, 7][0], atol=1e-16)
    return len(forms), stats, block, draws*len(forms)*K*K


STATS = ("K,p,vectors,evaluations,category,probability,abs_A,A2,W_gt_one,W2,joint,sign_flip,"
         "abs_main,abs_overlaps,abs_cross,mean_strip_energy,big_correction,"
         "Dt,Dr,Dt2,Dr2,DtDr,St,Sr,St2,Sr2,StSr,err_t2,err_r2")
PAIRS = "K,p,vectors,first,second,signed_x256"
NAMES = ["small", "large_other", "large_joint", "to_1", "to_2", "to_4",
         "to_8", "to_16", "to_32", "to_64", "above_64"]


def output(writer, pairs, cutoff=8, workers=4):
    writer.writerow(STATS.split(","))
    pairs.writerow(PAIRS.split(","))
    for K, p in ((5, 631), (6, 1297), (8, 4099)):
        if K > cutoff:
            continue
        vectors, stats, block, draws = calculate(K, p, workers)
        for name, row in zip(NAMES, stats):
            writer.writerow([K, p, vectors, draws, name, *(f"{v:.14g}" for v in row)])
        for i in range(3):
            for j in range(3):
                pairs.writerow([K, p, vectors, NAMES[i], NAMES[j], f"{block[i, j]:.14g}"])


if __name__ == "__main__":
    output(csv.writer(sys.stdout, lineterminator="\n"), csv.writer(sys.stderr, lineterminator="\n"),
           int(sys.argv[1]) if len(sys.argv) > 1 else 8)
