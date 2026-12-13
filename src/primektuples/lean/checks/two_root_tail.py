"""Simultaneous tails at distinct roots of the same arithmetic matrix."""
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
from row_energy_tail import CASES, THRESHOLDS


FIELDS = ("mass", "cubic", "pair_mass", "pair_cubic", "removed_mass", "removed_cubic",
          "retained_mass", "retained_cubic", "mean_cubed", "positive_mean_cubed",
          "weighted", "mediated", "retained_mediated")


@njit(nogil=True)
def accumulate(M, levels, sums, edges, values, gram):
    """Count ordered distinct roots. Axis zero selects d or the centered R."""
    K = len(M)
    values[:] = 0.
    for x in range(K):
        norm = 0.
        for y in range(K):
            norm += M[x, y]**2
        gram[x, x] = norm/K
        values[0, x] = gram[x, x]**2
        for a in range(x):
            v = w = 0.
            for y in range(K):
                h = M[x, y]*M[a, y]
                v += h
                w += h*h
            gram[x, a] = gram[a, x] = v/K
            z = gram[x, a]**2
            edges[0, x, a] = z
            edges[1, x, a] = z-w/K**2
            for j in range(2):
                values[j, x] += edges[j, x, a]
                values[j, a] += edges[j, x, a]

    for j in range(2):
        mu = np.sum(values[j])/K
        for i in range(len(levels)):
            sums[j, i, 8] += mu**3
            sums[j, i, 9] += max(mu, 0.)**3
        for x in range(K):
            u = values[j, x]
            for i, t in enumerate(levels):
                if u <= t:
                    break
                sums[j, i, 0] += 1.
                sums[j, i, 1] += u**3
            for a in range(x):
                v = values[j, a]
                h = edges[j, x, a]
                both = min(u, v)
                after = min(u-h, v-h)
                if max(both, after) <= levels[0]:
                    continue
                via = 0.
                for c in range(K):
                    if c != a and c != x:
                        via += gram[x, c]*gram[a, c]
                full = via+gram[x, a]*(gram[x, x]+gram[a, a])
                link = 2.*edges[0, x, a]
                for i, t in enumerate(levels):
                    if max(both, after) <= t:
                        break
                    if both > t:
                        sums[j, i, 2] += 2.
                        sums[j, i, 3] += 2.*(u*v)**3
                        sums[j, i, 10] += link*full**2
                        sums[j, i, 11] += link*via**2
                    if after > t:
                        sums[j, i, 4] += 2.
                        sums[j, i, 5] += 2.*((u-h)*(v-h))**3
                        if both > t:
                            sums[j, i, 6] += 2.
                            sums[j, i, 7] += 2.*(u*v)**3
                            sums[j, i, 12] += link*via**2


@njit(nogil=True)
def metrics(K, p, labels, forms, scale, mass, f, levels, fields):
    out = np.zeros((2, len(levels), fields))
    edges = np.empty((2, K, K))
    values = np.empty((2, K))
    M = np.empty((K, K))
    gram = np.empty_like(M)
    for l in range(len(scale)):
        sums = np.zeros_like(out)
        scaled = (scale[l]*labels) % p
        for b in range(len(forms)):
            for j in (1, 2):
                for x in range(K):
                    for y in range(K):
                        u = scaled[x*K+y]
                        M[x, y] = f[u*forms[b, 0] % p]*f[u*forms[b, j] % p]
                accumulate(M, levels, sums, edges, values, gram)
        out += sums*(mass[l]/(2*len(forms)))
    out[:, :, :2] /= K
    out[:, :, 2:8] /= K*(K-1)
    out[:, :, 10:] /= K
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
    writer.writerow(["K", "p", "vectors", "stat", "threshold", *FIELDS])
    for K, p in CASES:
        if K > cutoff:
            continue
        count, result = calculate(K, p)
        for name, block in zip(("d", "R"), result):
            for t, row in zip(THRESHOLDS, block):
                writer.writerow([K, p, count, name, int(t), *(f"{v:.14g}" for v in row)])


if __name__ == "__main__":
    output(csv.writer(sys.stdout, lineterminator="\n"), int(sys.argv[1]) if len(sys.argv)>1 else 10)
