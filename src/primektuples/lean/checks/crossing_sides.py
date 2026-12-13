"""Change in the side products after deleting both crossings."""
import csv
import sys

import numpy as np
from numba import njit

from cubic_lines import scales
from denominator_twists import allowed
from direction_moment import active_forms
from kloosterman_boxes import trace
from scalar_ratios import powers


def coefficients(K):
    """Spectra of the side adjacency and of the separate-line adjacency."""
    n = K-1
    side = np.array([2*n, n-1, -2])
    sep = np.array([n*n, -n, 1])
    before = side**2*sep
    change = 2*(n*side**2-n*n-sep)
    return np.stack((before, change, before-change), axis=1)/(K*K*n*n)


def projections(v, w):
    """Inner products on constants, row/column contrasts, and the remaining space."""
    K = v.shape[-1]
    total = (v*w).sum(axis=(-2, -1))
    u = v.sum(axis=-1)
    t = w.sum(axis=-1)
    constant = u.sum(axis=-1)*t.sum(axis=-1)/(K*K)
    lines = ((u*t).sum(axis=-1) +
             (v.sum(axis=-2)*w.sum(axis=-2)).sum(axis=-1))/K - 2*constant
    return np.stack((constant, lines, total-constant-lines), axis=-1)


@njit(nogil=True)
def fields(K, p, labels, forms, scale, squares):
    z = np.empty((2, len(scale), len(forms), K*K))
    for b in range(len(forms)):
        ids = (forms[b].reshape(3, 1)*labels) % p
        for l in range(len(scale)):
            for a in range(K*K):
                base = squares[scale[l]*ids[0, a] % p]
                for j in range(2):
                    z[j, l, b, a] = base*squares[scale[l]*ids[j+1, a] % p]-1
    return z.reshape(2, len(scale), len(forms), K, K)


def calculate(K, p):
    g = powers(p)
    law = [scales(p, K, g, int(t)) for t in g[:2]]
    forms = active_forms(K, p)
    count = len(forms)
    squares = trace(p)**2
    x, y = np.indices((K, K)).reshape(2, -1)+K
    score = np.zeros((3, 3))
    for j, t in enumerate(map(int, g)):
        if not allowed(p, K, -t*t % p, t):
            continue
        scale, mass = law[j % 2]
        v, w = fields(K, p, (t*y-t*t*x) % p, forms, scale, squares)
        vt = projections(v, v).sum(axis=1)
        vr = projections(v, w).sum(axis=1)
        all_pairs = projections(v.sum(axis=1), w.sum(axis=1))
        score[0] += mass @ vt/count
        score[1] += mass @ vr/count
        score[2] += mass @ (all_pairs-vr)/(count*(count-1))
    # Independent trace calculation with all cells present. A match means
    # equality in the field of a scalar, including across different forms.
    matches = [2*(2**len(set(a[:2]) & {b[0], b[2]})-1)
               for i, a in enumerate(forms) for j, b in enumerate(forms) if i != j]
    return count, score @ coefficients(K), [6., 2., np.mean(matches)]


def output(writer, cutoff=8):
    writer.writerow("K,p,vectors,pair,before_xK2,removed_xK2,after_xK2,model_xK2".split(","))
    for K, p in ((5, 631), (6, 1297), (8, 4099)):
        if K > cutoff:
            continue
        count, data, model = calculate(K, p)
        for label, (a, b, c), d in zip(("same_tt", "same_tr", "distinct_tr"), data, model):
            writer.writerow([K, p, count, label, *(f"{v:.14g}" for v in (a, b, c, d))])


if __name__ == "__main__":
    output(csv.writer(sys.stdout, lineterminator="\n"), int(sys.argv[1]) if len(sys.argv)>1 else 8)
