"""Fourth powers on direct Gram entries with strong alignment through other rows."""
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
from row_energy_tail import CASES


EPS = 1/200
TESTS = ("all", "large", "band", "angle", "alignment", "band_alignment", "selected")
FIELDS = ("pairs", "fourth", "thirteenth", "weighted")


def thresholds(K, eps=EPS):
    return np.array([K**(-2/5-eps), K**(-17/60+eps), K**(-2*(3/70+eps)),
                     K**(-1/5-eps), K**(11/20+eps), K**(6/5-eps)])


@njit(nogil=True)
def add(sums, j, z, u2):
    # One unordered pair contributes twice to the ordered sums.
    sums[j, 0] += 2.
    sums[j, 1] += 2.*z*z
    sums[j, 2] += 2.*z**6*np.sqrt(z)
    sums[j, 3] += 2.*z*u2


@njit(nogil=True)
def accumulate(M, cuts, sums, G, d):
    K = len(M)
    lo, hi, angle2, ratio, cap, factor = cuts
    d[:] = 0.
    for x in range(K):
        for y in range(x+1):
            v = 0.
            for c in range(K):
                v += M[x, c]*M[y, c]
            G[x, y] = G[y, x] = v/K
            d[x] += (v/K)**2
            if y != x:
                d[y] += (v/K)**2
    for x in range(K):
        for y in range(x):
            z = G[x, y]**2
            a = b = u = 0.
            for c in range(K):
                if c != x and c != y:
                    a += G[x, c]**2
                    b += G[y, c]**2
                    u += G[x, c]*G[y, c]
            w = u*u
            add(sums, 0, z, w)
            band = lo < z < hi
            if lo < z:
                add(sums, 1, z, w)
            if band:
                add(sums, 2, z, w)
            if w > angle2*a*b:
                add(sums, 3, z, w)
                if min(a, b) > ratio*max(a, b) and w > factor*z:
                    add(sums, 4, z, w)
                    if band:
                        add(sums, 5, z, w)
                        if max(d[x], d[y]) <= cap:
                            add(sums, 6, z, w)


@njit(nogil=True)
def metrics(K, p, labels, forms, scale, mass, f, cuts, tests, fields):
    out = np.zeros((tests, fields))
    d = np.empty(K)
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
                accumulate(M, cuts, sums, gram, d)
        out += sums*(mass[l]/(2*len(forms)))
    out[:, 3] /= K
    return out


def calculate(K, p, workers=4):
    g, f = powers(p), trace(p)
    law = [scales(p, K, g, int(t)) for t in g[:2]]
    forms = active_forms(K, p)
    x, y = np.indices((K, K)).reshape(2, -1)+K

    cuts = thresholds(K)

    def evaluate(j):
        t = int(g[j])
        scale, mass = law[j % 2]
        return metrics(K, p, (t*y-t*t*x) % p, forms, scale, mass, f,
                       cuts, len(TESTS), len(FIELDS))

    js = [j for j, t in enumerate(map(int, g)) if allowed(p, K, -t*t % p, t)]
    result = evaluate(js[0])
    with ThreadPoolExecutor(max_workers=workers) as pool:
        for part in pool.map(evaluate, js[1:]):
            result += part
    return len(forms), result


def output(writer, cutoff=10):
    writer.writerow(["K", "p", "vectors", "epsilon", "test", *FIELDS])
    for K, p in CASES:
        if K > cutoff:
            continue
        count, result = calculate(K, p)
        for test, row in zip(TESTS, result):
            writer.writerow([K, p, count, EPS, test, *(f"{v:.14g}" for v in row)])


if __name__ == "__main__":
    output(csv.writer(sys.stdout, lineterminator="\n"), int(sys.argv[1]) if len(sys.argv)>1 else 10)
