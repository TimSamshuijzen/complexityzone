"""Mixed cycle and rooted six-cycle statistics on the original sample."""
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


@njit(nogil=True)
def metrics(K, p, labels, forms, scale, f):
    """Return A, B, Q and mean(C sqrt(D)) before taking sample moments."""
    out = np.empty((len(scale), 4))
    M = np.empty((K, K))
    G = np.empty_like(M)
    for l in range(len(scale)):
        D = np.ones(K)
        C = np.ones(K)
        scaled = (scale[l]*labels) % p
        for b in range(len(forms)):
            for j in (1, 2):
                for x in range(K):
                    for y in range(K):
                        u = scaled[x*K+y]
                        M[x, y] = f[u*forms[b, 0] % p]*f[u*forms[b, j] % p]
                for x in range(K):
                    for u in range(x+1):
                        val = 0.
                        for y in range(K):
                            val += M[x, y]*M[u, y]
                        G[x, u] = G[u, x] = val/K
                for x in range(K):
                    d = c = 0.
                    for u in range(K):
                        d += G[x, u]**2
                        val = 0.
                        for a in range(K):
                            val += G[x, a]*G[u, a]
                        c += G[x, u]*val
                    D[x] += d/K**4
                    C[x] += c/K**4
        out[l, 0] = D.mean()
        out[l, 1] = C.mean()
        out[l, 2] = (C*C).mean()
        out[l, 3] = (C*np.sqrt(D)).mean()
    return out


def calculate(K, p, workers=4):
    g, f = powers(p), trace(p)
    law = [scales(p, K, g, int(t)) for t in g[:2]]
    forms = active_forms(K, p)
    x, y = np.indices((K, K)).reshape(2, -1)+K

    def evaluate(j):
        t = int(g[j])
        scale, mass = law[j % 2]
        A, B, Q, R = metrics(K, p, (t*y-t*t*x) % p, forms, scale, f).T
        keep = ((K**.59 < B) & (B < K**1.01) & (K**.19 < A) & (A < K**.41)
                & (Q > K**1.38) & (R > K**(-1/25)*np.sqrt(Q*A)))
        # Every statistic except the indicator equals 1 on an excluded grid.
        stats = np.array([A, B, Q, A*B, B**1.5, R/np.sqrt(Q*A), keep])
        return np.r_[stats @ mass, B.max(), mass.sum()]

    js = [j for j, t in enumerate(map(int, g)) if allowed(p, K, -t*t % p, t)]
    result = evaluate(js[0])
    with ThreadPoolExecutor(max_workers=workers) as pool:
        for part in pool.map(evaluate, js[1:]):
            result[:7] += part[:7]
            result[7] = max(result[7], part[7])
            result[8] += part[8]
    result[:6] += 1-result[8]
    return len(forms), result


def output(writer, cutoff=10):
    writer.writerow("K,p,vectors,A,B,Q,AB,B_3_2,alignment,selected_mass,max_B,grid_mass".split(","))
    for K, p in ((5, 631), (6, 1297), (7, 2437), (8, 4099), (9, 6571), (10, 10009)):
        if K <= cutoff:
            count, result = calculate(K, p)
            writer.writerow([K, p, count, *(f"{v:.14g}" for v in result)])


if __name__ == "__main__":
    output(csv.writer(sys.stdout, lineterminator="\n"), int(sys.argv[1]) if len(sys.argv)>1 else 10)
