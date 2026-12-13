"""Möbius-weighted dilate squares at gap two. Run from the Lean directory."""
import csv
from math import isqrt
from pathlib import Path
import sys

import numpy as np
from numba import njit

from common_heights import heights
from cubic_lines import scales
from denominator_twists import allowed
from fixed_triangles import sample
from kloosterman_boxes import trace
from scalar_ratios import powers
from selected_rectangles import next_prime
from single_twist import mobius


def geometry(K):
    """Private cells at each anchor and the mask for sharing another row or column."""
    if (K-1)**2 > 63:
        raise ValueError("the private-cell mask uses at most 63 bits")
    cells = []
    for z in range(K*K):
        x, y = divmod(z, K)
        cells.append([(x*K+j, i*K+y, i*K+j) for i in range(K) if x != i
                      for j in range(K) if y != j])
    masks = []
    side = K-1
    for i in range(side**2):
        masks.append(sum(1 << j for j in range(side**2)
                         if i//side == j//side or i % side == j % side))
    bits = np.zeros(67, dtype=np.int64)
    for i in range(side**2):
        bits[(1 << i) % 67] = i
    return np.array(cells), np.array(masks), bits


@njit
def slot_masks(z, ids, cells, masks, slots, good, extra, seen, blocks, stamp):
    """Clean single rectangles and flag the additional cross-rectangle collisions."""
    size = len(masks)
    for i in range(size):
        for j in range(2):
            slots[j, i, 0] = ids[0, z]
            slots[j, i, 4] = ids[j+1, z]
            for k in range(3):
                slots[j, i, k+1] = ids[0, cells[z, i, k]]
                slots[j, i, k+5] = ids[j+1, cells[z, i, k]]
            stamp += 1
            good[j, i] = True
            for a in range(8):
                key = slots[j, i, a]
                if seen[key] == stamp:
                    good[j, i] = False
                seen[key] = stamp
        # Skip only the shared s slot. Each rectangle is internally clean.
        if good[1, i]:
            for a in range(1, 8):
                blocks[slots[1, i, a]] |= 1 << i
    for i in range(size):
        mask = 0
        for a in range(1, 8):
            mask |= blocks[slots[0, i, a]]
        extra[i] = mask & ~masks[i]
    for i in range(size):
        for a in range(1, 8):
            blocks[slots[1, i, a]] = 0
    return stamp


@njit
def rectangle_bins(K, p, labels, forms, scales_, log, trace_, cells, masks, bits,
                   retain_anchors=False):
    """Sum valid Q by row and column, then remove remaining label conflicts."""
    L, side = len(scales_), K-1
    size = side**2
    # Optionally retain the vector and common cell for determinant tests.
    bins = np.zeros((L, len(forms)*K*K if retain_anchors else p-1))
    seen = np.zeros(p, np.int64)
    blocks = np.zeros(p, np.int64)
    ids = np.empty((3, K*K), np.int64)
    pairs = np.empty((L, 2, K*K))
    slots = np.empty((2, size, 8), np.int64)
    good = np.empty((2, size), np.bool_)
    extra = np.empty(size, np.int64)
    rows, cols, Q = np.empty(side), np.empty(side), np.empty(size)
    stamp = 0
    for b in range(len(forms)):
        for j in range(3):
            ids[j] = (forms[b, j]*labels) % p
        for l in range(L):
            for i in range(K*K):
                s = trace_[scales_[l]*ids[0, i] % p]
                for j in range(2):
                    pairs[l, j, i] = s*trace_[scales_[l]*ids[j+1, i] % p]
        for z in range(K*K):
            stamp = slot_masks(z, ids, cells, masks, slots, good, extra, seen, blocks, stamp)
            column = b*K*K+z if retain_anchors else log[ids[0, z]]
            for l in range(L):
                rows[:] = 0.
                cols[:] = 0.
                total = 0.
                for i in range(size):
                    value = 0.
                    if good[1, i]:
                        value = pairs[l, 1, z]
                        for k in range(3):
                            value *= pairs[l, 1, cells[z, i, k]]
                    Q[i] = value
                    rows[i//side] += value
                    cols[i % side] += value
                    total += value
                result = 0.
                for i in range(size):
                    if not good[0, i]:
                        continue
                    partner = total-rows[i//side]-cols[i % side]+Q[i]
                    mask = extra[i]
                    while mask:
                        bit = mask & -mask
                        partner -= Q[bits[bit % 67]]
                        mask -= bit
                    for k in range(3):
                        partner *= pairs[l, 0, cells[z, i, k]]
                    result += partner
                bins[l, column] += pairs[l, 0, z]*result
    return bins


def correlation(K):
    """Average first-slot autocorrelation, including the archive factor 256."""
    if K < 4:
        raise ValueError("the sample starts at K=4")
    p, vectors = next_prime(K**4), sample(K)[0]
    f, orbit = trace(p), powers(p)
    log = np.zeros(p, dtype=int)
    log[orbit] = np.arange(p-1)
    cells, masks, bits = geometry(K)
    forms = np.array([(2*m, 5*n, m+7*n) for m, n in vectors
                      if len({0, 2*m % p, 5*n % p, (m+7*n) % p}) == 4])
    coords = np.arange(K, 2*K)
    spectrum = np.zeros(p-1)
    for t in map(int, orbit):
        u, v = -t*t % p, t
        if not allowed(p, K, u, v):
            continue
        a, mass = scales(p, K, orbit, t)
        if not len(a):
            continue
        labels = ((u*coords[:, None]+v*coords) % p).ravel()
        # A common nonzero dilation of all labels cancels in each correlation.
        bins = rectangle_bins(K, p, labels, forms, a, log, f, cells, masks, bits)*(16/K**8)
        spectrum += np.sum(mass[:, None]*abs(np.fft.fft(bins, axis=1))**2, axis=0)
    out = np.zeros(p)
    out[orbit] = np.fft.ifft(spectrum).real
    np.testing.assert_allclose(out.sum(), spectrum[0], atol=1e-14)
    return out


def gram(C, J):
    """Symmetrized dilate Gram matrix, with positive integer indices 1 through J."""
    p = len(C)
    a = np.arange(1, J+1)
    b = np.array([pow(int(x), -1, p) for x in a])
    ratios = np.outer(a, b) % p
    return C[ratios]+C[-ratios]


def square_rows(K, C):
    """One row per divisor, separating the diagonal and the heights above K."""
    p, J = len(C), isqrt(len(C))//2
    if not 1 <= K < J:
        raise ValueError("empty height band")
    G = gram(C, J)
    m, n = np.indices(G.shape)+1
    high = np.maximum(m, n) > K*np.gcd(m, n)
    mu = mobius(J)
    for d in range(1, J+1):
        X, Y = J//d, K//d
        big, small = G[:X, :X].sum(), G[:Y, :Y].sum()
        diag = (X-Y)*G[0, 0]
        tail = G[:X, :X][high[:X, :X]].sum()
        yield K, p, d, int(mu[d]), X, Y, big, small, diag, big-small-diag, tail


def phase_values(K, C, width=None):
    """All quadratic phases of the primitive band. Optionally keep a diagonal strip."""
    p, J = len(C), isqrt(len(C))//2
    G = gram(C, J)
    m, n = np.indices(G.shape)+1
    keep = (np.maximum(m, n) > K) & (np.gcd(m, n) == 1)
    if width is not None:
        keep &= abs(m-n) <= width
    frequencies = (m*m-n*n) % p
    bins = np.bincount(frequencies[keep], weights=G[keep], minlength=p)
    return np.fft.fft(bins).real


def profile(K, C):
    p, J = len(C), isqrt(len(C))//2
    h = heights(p)
    direct = C[(h > K) & (h <= J)].sum()
    A = np.array(list(square_rows(K, C)))
    w = A[:, 3]
    raw, diag, off, high = A[:, 6]-A[:, 7], A[:, 8], A[:, 9], A[:, 10]
    P = phase_values(K, C)
    np.testing.assert_allclose([w@raw, w@off, w@high, P[0]], direct, atol=1e-14)
    np.testing.assert_allclose([w@diag, P.mean()], 0, atol=1e-14)
    strip = phase_values(K, C, 1)[0]
    return (K, p, J, C.sum(), direct, abs(w*raw).sum(), abs(w*diag).sum(),
            abs(w*off).sum(), abs(w*high).sum(), high[0], strip, direct-strip,
            np.sqrt(np.mean(P**2)), np.max(abs(P)), np.sum(abs(P) >= abs(P[0])),
            np.linalg.norm(gram(C, J)))


def archived():
    groups = {}
    with Path(__file__).with_name("mobius_correlations.csv").open() as f:
        for row in csv.DictReader(f):
            k, p, a = map(int, (row["K"], row["p"], row["a"]))
            if k not in groups:
                groups[k] = np.zeros(p)
            groups[k][a] = float(row["correlation"])
    return groups.items()


def output(mode, writer):
    if mode == "--correlations":
        writer.writerow(["K", "p", "a", "correlation"])
        for K in range(4, 9):
            C = correlation(K)
            writer.writerows((K, len(C), a, f"{x:.16g}") for a, x in enumerate(C) if a)
    elif mode == "--scales":
        writer.writerow(["K", "p", "d", "mu", "J_div_d", "K_div_d", "big", "small",
                         "diagonal", "off_diagonal", "height_above_K"])
        for K, C in archived():
            writer.writerows(square_rows(K, C))
    elif not mode:
        writer.writerow(["K", "p", "J", "clean", "band", "raw_l1", "diagonal_l1", "off_l1",
                         "high_l1", "high_first", "strip_1", "outside_strip_1", "phase_rms",
                         "phase_peak", "as_large_as_zero", "gram_frobenius"])
        for K, C in archived():
            writer.writerow(profile(K, C))
    else:
        raise ValueError("expected --correlations, --scales or no argument")


if __name__ == "__main__":
    output(sys.argv[1] if len(sys.argv) > 1 else "", csv.writer(sys.stdout, lineterminator="\n"))
