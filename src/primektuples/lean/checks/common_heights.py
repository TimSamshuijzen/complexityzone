"""Height bands at the common cell on the two cubic lines."""
import csv
from math import gcd, isqrt
import sys

import numpy as np

from cubic_lines import scales, slots
from denominator_twists import allowed
from fixed_triangles import sample
from kloosterman_boxes import trace
from scalar_ratios import powers
from selected_rectangles import next_prime

try:
    from numba import njit
except ImportError:
    def njit(f):
        return f


def heights(p):
    """Minimum height of a signed reduced fraction for each field unit."""
    H = isqrt(p)+1
    height = np.full(p, p, dtype=np.int64)
    for v in range(1, H+1):
        inv = pow(v, -1, p)
        for u in range(1, H+1):
            if gcd(u, v) == 1:
                a = u*inv % p
                height[a] = height[-a] = min(height[a], max(u, v))
    if np.max(height[1:]) > H:
        raise ArithmeticError("uncovered field element")
    return height


def compressed_slots(p, K, B):
    """Use one column per distinct two-coefficient polynomial."""
    rows = slots(p, K, B)
    if not len(rows):
        raise ValueError("need active shapes")
    coeff, inv = np.unique(rows.reshape(-1, 2), axis=0, return_inverse=True)
    inv = inv.reshape(-1, 15)
    centers, node = np.unique(inv[:, [0, 7, 11]], axis=0, return_inverse=True)
    return coeff, inv, centers, node.ravel()


@njit
def aggregate(p, values, labels, inv, node, count):
    """Within each (vector, common cell) sum all internally clean products."""
    totals = np.zeros((len(values), count))
    seen = np.full(p, -1, dtype=np.int64)
    for i in range(len(inv)):
        ok = True
        for k in range(15):
            col = labels[inv[i, k]]
            if seen[col] == i:
                ok = False
                break
            seen[col] = i
        if ok:
            for j in range(len(values)):
                w = values[j, inv[i, 0]]
                for k in range(15):
                    w *= values[j, inv[i, k]]
                totals[j, node[i]] += w
    return totals


@njit
def bands(p, height, reciprocal, centers, gram, absolute):
    """Minimum of nine heights counts each pair once, including ties."""
    bins = np.zeros((p, 5))
    for i in range(len(centers)):
        for j in range(len(centers)):
            first = centers[j, 0]*reciprocal[centers[i, 0]] % p
            h = height[first]
            least = h
            for u in range(3):
                for v in range(3):
                    a = centers[j, v]*reciprocal[centers[i, u]] % p
                    least = min(least, height[a])
            bins[h, 0] += gram[i, j]
            bins[h, 1] += absolute[i, j]
            bins[least, 2] += gram[i, j]
            bins[least, 3] += absolute[i, j]
            if first == 1:
                bins[h, 4] += gram[i, j]
    return bins


def profile(K):
    if K < 4:
        raise ValueError("the archived sample starts at K=4")
    p, B = next_prime(K**4), sample(K)[0]
    f, orbit = trace(p), powers(p)
    height = heights(p)
    reciprocal = np.array([0]+[pow(i, -1, p) for i in range(1, p)])
    coeff, inv, centers, node = compressed_slots(p, K, B)
    hist = np.zeros((p, 5))
    expected = 0.
    for t in map(int, orbit):
        u, v = -t*t % p, t
        if not allowed(p, K, u, v):
            continue
        a, mass = scales(p, K, orbit, t)
        if not len(a):
            continue
        labels = (u*coeff[:, 0]+v*coeff[:, 1]) % p
        values = f[a[:, None]*labels % p]
        V = aggregate(p, values, labels, inv, node, len(centers))*(16/K**8)
        expected += mass @ (V.sum(axis=1)**2)
        gram = V.T @ (mass[:, None]*V)
        absolute = abs(V).T @ (mass[:, None]*abs(V))
        hist += bands(p, height, reciprocal, labels[centers], gram, absolute)
    np.testing.assert_allclose(hist.sum(axis=0)[[0, 2]], expected, atol=1e-14)
    np.testing.assert_allclose(hist[:, 1].sum(), hist[:, 3].sum(), atol=1e-14)
    return [[K, p, h, int(np.sum(height == h)), *(f"{v:.12g}" for v in hist[h])]
            for h in range(1, max(height[1:])+1) if np.any(height == h)]


if __name__ == "__main__":
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(["K", "p", "height", "ratios", "first_signed", "first_absolute",
                     "nine_signed", "nine_absolute", "first_equal"])
    for K in range(4, 7):
        writer.writerows(profile(K))
