"""Four-cycle extension to a square of slopes on the original gap-two sample."""
from concurrent.futures import ThreadPoolExecutor
import csv
import sys

import numpy as np
from numba import njit

from anchor_pin_cycles import metrics
from cubic_lines import scales
from denominator_twists import allowed
from direction_moment import active_forms
from kloosterman_boxes import trace
from scalar_ratios import powers


@njit(nogil=True)
def square(K, p, labels, slopes, scale, f):
    """Repeated coordinates, distinct coordinates, and equal slopes within the latter."""
    out = np.zeros((len(scale), 3))
    n = len(slopes)
    values = np.empty((K, K, n))
    for l in range(len(scale)):
        for x in range(K):
            for y in range(K):
                t = (scale[l]*labels[x*K+y]) % p
                for a in range(n):
                    values[x, y, a] = f[(t*slopes[a]) % p]
        for x in range(K):
            for u in range(x+1):
                for y in range(K):
                    for v in range(y+1):
                        total = same = 0.
                        for a in range(n):
                            h = values[x, y, a]*values[x, v, a]*values[u, y, a]*values[u, v, a]
                            total += h
                            same += h*h
                        if x != u and y != v:
                            out[l, 1] += 4*total**2
                            out[l, 2] += 4*same
                        else:
                            out[l, 0] += (1 if x == u and y == v else 2)*total**2
    return out/K**7


def calculate(K, p, workers=4):
    g, f = powers(p), trace(p)
    law = [scales(p, K, g, int(t)) for t in g[:2]]
    forms = active_forms(K, p)
    slopes = np.unique(forms)
    x, y = np.indices((K, K)).reshape(2, -1)+K

    def evaluate(j):
        t = int(g[j])
        scale, mass = law[j % 2]
        labels = (t*y-t*t*x) % p
        d, w, same = square(K, p, labels, slopes, scale, f).T
        A, B = metrics(K, p, labels, forms, scale, f).T[:2]
        # At most one occurrence of an ordered pair per role.
        if np.any(A > 1+2*(d+w)+1e-11):
            raise ArithmeticError("slope square does not dominate the original trace")
        r = np.maximum(0., A-1-2*d)
        stats = np.array([d, w, same, A-1, A*B-1, w*B, r*B])
        return np.r_[stats @ mass, w.max(), ((A-1)/(2*(d+w))).max()]

    js = [j for j, t in enumerate(map(int, g)) if allowed(p, K, -t*t % p, t)]
    result = evaluate(js[0])
    with ThreadPoolExecutor(max_workers=workers) as pool:
        for part in pool.map(evaluate, js[1:]):
            result[:7] += part[:7]
            result[7:] = np.maximum(result[7:], part[7:])
    # All traces vanish on discarded grids. Both A and B have an added 1.
    result[3:5] += 1
    return len(forms), len(slopes), result


CASES = ((5, 631), (6, 1297), (7, 2437), (8, 4099), (9, 6571), (10, 10009))


def output(writer, cutoff=10):
    writer.writerow("K,p,vectors,slopes,D,W,W_same,A,AB,WB,RB,max_W,max_fraction".split(","))
    for K, p in CASES:
        if K <= cutoff:
            count, n, result = calculate(K, p)
            writer.writerow([K, p, count, n, *(f"{v:.14g}" for v in result)])


if __name__ == "__main__":
    output(csv.writer(sys.stdout, lineterminator="\n"), int(sys.argv[1]) if len(sys.argv)>1 else 10)
