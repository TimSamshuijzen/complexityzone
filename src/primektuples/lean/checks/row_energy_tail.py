"""Upper tails for the short-denominator sample, with excluded grids set to zero."""
from concurrent.futures import ThreadPoolExecutor
import csv
import sys

import numpy as np
from numba import njit

from cubic_lines import scales
from denominator_twists import allowed
from direction_moment import active_forms
from kloosterman_boxes import trace
from scalar_ratios import powers


CASES = ((5, 631), (6, 1297), (7, 2437), (8, 4099), (9, 6571), (10, 10009))
THRESHOLDS = np.array([0., 1., 2., 4., 8., 16., 32., 64.])
FIELDS = ("mass", "cubic", "fourth", "self_cubic", "off_cubic", "trim_cubic",
          "spread_cubic", "R_mass", "R_positive", "R_negative", "R_fourth",
          "F", "F_energy_sq", "R_sq_repeated")


@njit(nogil=True)
def accumulate(M, levels, out):
    """For each row, use strict d > T or (for R columns) |R| > T."""
    K = len(M)
    for x in range(K):
        norm = off = baseline = F = largest = repeated = 0.
        for a in range(K):
            v = w = 0.
            for y in range(K):
                h = M[x, y]*M[a, y]
                v += h
                w += h*h
            z = (v/K)**2
            if a == x:
                norm = z
            else:
                off += z
                baseline += w/K**2
                F += z*z
                repeated += (z-w/K**2)**2
                largest = max(largest, z)
        d = norm+off
        R = off-baseline
        for i, t in enumerate(levels):
            if d <= t and abs(R) <= t:
                break
            if d > t:
                out[i, 0] += 1
                out[i, 1] += d**3
                out[i, 2] += d**4
                out[i, 3] += norm**3
                out[i, 4] += off**3
                out[i, 5] += (off-largest)**3
                if 2*off**2 >= (K-1)*F:
                    out[i, 6] += off**3
                out[i, 11] += F
                out[i, 12] += F*d*d
            if R > t:
                out[i, 7] += 1
                out[i, 8] += R**3
            if R < -t:
                out[i, 9] -= R**3
            if abs(R) > t:
                out[i, 10] += R**4
                out[i, 13] += repeated*R**2


@njit(nogil=True)
def metrics(K, p, labels, forms, scale, mass, f, levels, fields):
    out = np.zeros((len(levels), fields))
    M = np.empty((K, K))
    for l in range(len(scale)):
        sums = np.zeros_like(out)
        scaled = (scale[l]*labels) % p
        for b in range(len(forms)):
            for j in (1, 2):
                for x in range(K):
                    for y in range(K):
                        u = scaled[x*K+y]
                        M[x, y] = f[u*forms[b, 0] % p]*f[u*forms[b, j] % p]
                accumulate(M, levels, sums)
        out += sums*(mass[l]/(2*K*len(forms)))
    return out


def calculate(K, p, workers=4):
    g, f = powers(p), trace(p)
    law = [scales(p, K, g, int(t)) for t in g[:2]]
    forms = active_forms(K, p)
    x, y = np.indices((K, K)).reshape(2, -1)+K

    def evaluate(j):
        t = int(g[j])
        scale, mass = law[j % 2]
        return metrics(K, p, (t*y-t*t*x) % p, forms, scale, mass, f,
                       THRESHOLDS, len(FIELDS))

    js = [j for j, t in enumerate(map(int, g)) if allowed(p, K, -t*t % p, t)]
    result = evaluate(js[0])
    with ThreadPoolExecutor(max_workers=workers) as pool:
        for part in pool.map(evaluate, js[1:]):
            result += part
    return len(forms), result


def output(writer, cutoff=10):
    writer.writerow(["K", "p", "vectors", "threshold", *FIELDS])
    for K, p in CASES:
        if K > cutoff:
            continue
        count, result = calculate(K, p)
        for t, row in zip(THRESHOLDS, result):
            writer.writerow([K, p, count, int(t), *(f"{v:.14g}" for v in row)])


if __name__ == "__main__":
    output(csv.writer(sys.stdout, lineterminator="\n"), int(sys.argv[1]) if len(sys.argv)>1 else 10)
