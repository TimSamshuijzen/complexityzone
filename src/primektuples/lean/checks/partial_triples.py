"""Signed partial triples split by the determinant of their common cells."""
import csv
from math import isqrt
import sys

import numpy as np
from numba import njit

from common_heights import heights
from cubic_lines import scales
from denominator_twists import allowed
from fixed_triangles import sample
from kloosterman_boxes import trace
from mobius_squares import archived, geometry, rectangle_bins
from scalar_ratios import powers


def masks(K, p, orbit):
    """Integer numerator of the partial-triple test and the occupancy."""
    n = p//2
    if n % 3:
        raise ValueError("the sign quotient must contain a cube root of unity")
    h = heights(p)[orbit[:n]]
    S = ((K < h) & (h <= isqrt(p)//2)).astype(int)
    count = np.tile(S.reshape(3, -1).sum(axis=0), 3)
    return count-3*S, count


@njit
def accumulate(layers, gram, det, indices):
    """Use ordered pairs. The gram matrix has already averaged over scales."""
    n = layers.shape[1]
    for i in range(len(indices)):
        for j in range(len(indices)):
            r = indices[j]-indices[i]
            if r < 0:
                r += n
            layers[det[i, j], r] += gram[i, j]


@njit
def add_masks(sums, indices, test, occ):
    """Sum over the entire direction coset, using zero at a zero label."""
    for i, a in enumerate(indices):
        if a < 0:
            continue
        for j, b in enumerate(indices):
            if b >= 0:
                r = (b-a) % len(test)
                if test[r]:
                    sums[occ[r]-1, i, j] += test[r]


def determinant_layers(K, p, forms, observer=None):
    """Recompute folded autocorrelations by |xy'-x'y| from the clean rectangles."""
    n = p//2
    orbit, f = powers(p), trace(p)
    log = np.zeros(p, dtype=int)
    log[orbit] = np.arange(p-1) % n
    cells, private, bits = geometry(K)
    coords = np.arange(K, 2*K)
    scalar, groups = np.unique(forms[:, 0], return_inverse=True)
    x = np.repeat(coords, K)
    y = np.tile(coords, K)
    X, Y = np.tile(x, len(scalar)), np.tile(y, len(scalar))
    det = abs(X[:, None]*Y-Y[:, None]*X)
    layers = np.zeros((det.max()+1, n))
    # Each parity of the exponent gives one square class of directions.
    test, occ = masks(K, p, orbit)
    log[0] = -1
    means = np.zeros((2, 2, *det.shape), dtype=np.int32)
    weights = np.zeros((2, *det.shape))
    for j, t in enumerate(map(int, orbit)):
        u, v = -t*t % p, t
        labels = (u*x+v*y) % p
        indices = log[(scalar[:, None]*labels % p).ravel()]
        add_masks(means[j % 2], indices, test, occ)
        if not allowed(p, K, u, v):
            continue
        a, mass = scales(p, K, orbit, t)
        if not len(a):
            continue
        values = rectangle_bins(K, p, labels, forms, a, log, f, cells, private, bits, True)
        # Sum vectors with the same first form at the same cell before pairing.
        bins = np.zeros((len(a), len(scalar), K*K))
        for i, group in enumerate(groups):
            bins[:, group] += values[:, i*K*K:(i+1)*K*K]
        bins = bins.reshape(len(a), -1)*(16/K**8)
        gram = bins.T @ (mass[:, None]*bins)
        weights[j % 2] += gram
        accumulate(layers, gram, det, indices)
        if observer is not None:
            observer(t, indices, gram)
    base = np.zeros((len(layers), 2))
    for r in range(2):
        terms = np.sum(weights*means[:, r], axis=0)/(3*n)
        base[:, r] = np.bincount(det.ravel(), weights=terms.ravel())
    # Treat parallel cells directly, without centering.
    base[0] = 0.
    return layers, base


def decompose(A, test, occ):
    """Signed mask, the two types of partial triples, and their Fourier split."""
    n = len(A)
    k = n//3
    one, two = ((A @ (test*(occ == r)))/3 for r in (1, 2))
    E = np.fft.fft(A)
    B = np.fft.fft((occ-test)/3)
    np.testing.assert_allclose(E.imag, 0, atol=1e-14)
    spectrum = -(E.real*B.real)/n
    pair = spectrum[k]+spectrum[2*k] if k % 3 else 0.
    total = spectrum[np.arange(n) % 3 != 0].sum()
    np.testing.assert_allclose(total, one+two, atol=1e-15)
    return one, two, one+two, pair, total-pair


def rows(K, C, observer=None):
    p, n = len(C), len(C)//2
    g = powers(p)
    test, occ = masks(K, p, g)
    forms = np.array([(2*m, 5*r, m+7*r) for m, r in sample(K)[0]
                      if len({0, 2*m % p, 5*r % p, (m+7*r) % p}) == 4])
    layers, base = determinant_layers(K, p, forms, observer)
    reference = C[g[:n]]+C[-g[:n]]
    np.testing.assert_allclose(layers.sum(axis=0), reference, atol=2e-16, rtol=1e-10)
    for d, A in enumerate(layers):
        if A.any():
            yield K, p, n//3, d, *decompose(A, test, occ), *base[d]


HEADER = "K,p,k,abs_det,one,two,delta,minus_order_three,minus_remaining,mean_one,mean_two"


def output(writer, cutoff=8):
    writer.writerow(HEADER.split(","))
    for K, C in archived():
        if K <= cutoff and len(C) % 6 == 1:
            for row in rows(K, C):
                writer.writerow([*row[:4], *(f"{x:.14g}" for x in row[4:])])


if __name__ == "__main__":
    output(csv.writer(sys.stdout, lineterminator="\n"), int(sys.argv[1]) if len(sys.argv) > 1 else 8)
