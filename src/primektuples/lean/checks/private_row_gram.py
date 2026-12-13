"""Sample energies for the one-private-row calculation."""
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
    """Average over active vectors and both roles. Rows of output are samples."""
    out = np.zeros((len(scale), 6))
    count = 2*len(forms)
    M = np.empty((K, K))
    G = np.empty_like(M)
    H = np.empty_like(M)
    A = np.empty_like(M)
    C = np.empty_like(M)
    for l in range(len(scale)):
        C[:] = 0.
        for b in range(len(forms)):
            for j in (1, 2):
                for x in range(K):
                    for y in range(K):
                        u = scale[l]*labels[x*K+y] % p
                        M[x, y] = f[u*forms[b, 0] % p]*f[u*forms[b, j] % p]
                for x in range(K):
                    for a in range(K):
                        v = 0.
                        for y in range(K):
                            v += M[x, y]*M[a, y]
                        G[x, a] = v/K
                        H[x, a] = G[x, a] if x != a else 0.
                B = D = cubic = 0.
                for x in range(K):
                    d = 0.
                    for a in range(K):
                        v = w = 0.
                        for y in range(K):
                            v += G[x, y]*G[y, a]
                            w += H[x, y]*H[y, a]
                        B += v*G[x, a]/K
                        D += H[x, a]**4
                        d += G[x, a]**2
                        A[x, a] = G[x, a]*w/K
                    cubic += d**3/K
                out[l, 0] += B/count
                out[l, 1] += B*B/count
                out[l, 2] += D/count
                out[l, 3] += cubic/count
                C += A/count
        out[l, 4] = np.sum(C*C)
        out[l, 5] = out[l, 0]*np.sqrt(out[l, 4])
    return out


def calculate(K, p, workers=4):
    g, f = powers(p), trace(p)
    law = [scales(p, K, g, int(t)) for t in g[:2]]
    forms = active_forms(K, p)
    x, y = np.indices((K, K)).reshape(2, -1)+K

    def evaluate(j):
        t = int(g[j])
        scale, mass = law[j % 2]
        stats = metrics(K, p, (t*y-t*t*x) % p, forms, scale, f)
        # Square of the sample mean across vectors, also before the K^-4 weighting.
        e = 1+(2*len(forms)/K**4)*stats[:, [0, 2, 3]]
        large = (e > K**np.array([3/5, 1/5, 9/10])).all(axis=1)
        return np.r_[mass @ stats, mass @ stats[:, 0]**2, mass[large].sum(), e[:, 0].max()]

    js = [j for j, t in enumerate(map(int, g)) if allowed(p, K, -t*t % p, t)]
    result = evaluate(js[0])
    with ThreadPoolExecutor(max_workers=workers) as pool:
        for part in pool.map(evaluate, js[1:]):
            result[:-1] += part[:-1]
            result[-1] = max(result[-1], part[-1])
    return len(forms), result


def output(writer, cutoff=10):
    writer.writerow("K,p,vectors,B,B2,D,row_cubic,gram_sq,B_gram,sample_B2,rare_mass,max_B".split(","))
    for K, p in ((5, 631), (6, 1297), (7, 2437), (8, 4099), (9, 6571), (10, 10009)):
        if K > cutoff:
            continue
        count, result = calculate(K, p)
        writer.writerow([K, p, count, *(f"{v:.14g}" for v in result)])


if __name__ == "__main__":
    output(csv.writer(sys.stdout, lineterminator="\n"), int(sys.argv[1]) if len(sys.argv)>1 else 10)
