"""Direct overlap check at gap two. Memory O(X), with optional trial division."""
from argparse import ArgumentParser
from math import isqrt, log, prod

import numpy as np

from fifth_root import trial
from survival import primes_through


def audit(x, verify=False):
    if not 729 <= x <= 10**8:
        raise ValueError("use 729 <= X <= 10^8 for the in-memory check")
    ps = primes_through(isqrt(x))
    least = np.zeros(x+1, dtype=np.uint16)
    for p in reversed(ps):
        least[p*p::p] = p
    weights = np.zeros(isqrt(x)+1)
    w = 1.
    for p in ps:
        if p**6 > x:
            weights[p] = 2*(1-w)
            w *= (p-2)/(p-1)
    z = max(p for p in ps if p**5 <= x)
    y = max((p for p in ps if p**14 <= x), default=1)
    high = max(p for p in ps if p**200 <= x**99)

    # Count distinct marks with composite cofactor. Separately tag the
    # marked semiprime case, including prime squares with an allowed mark.
    marks = np.zeros(x+1, dtype=np.uint8)
    marked_two = np.zeros(x+1, dtype=np.bool_)
    for p in ps:
        if z < p <= high:
            cut = max((v for v in ps if v**14*p*p <= x), default=1)
            t = least[1:x//p+1]
            marks[p::p] += t > cut
            marked_two[p*p::p] = least[p:x//p+1] == 0

    # Collect oriented rows directly from m, n=m+2 or n=m-2.
    E = L = C0 = F = overlap = positive = negative = 0.
    ap = aq = ga = cu = ct = at = pairs = nu = g2 = 0.
    for start in range(isqrt(x)+1, x+1, 200_000):
        m = np.arange(start, min(start+200_000, x+1), dtype=np.int64)
        m = m[least[m] > z]
        p = least[m]
        r = m//p
        t = least[r]
        two = t == 0
        three = (t > 0) & (least[r//np.maximum(t, 1)] == 0)
        for diff in (-2, 2):
            ok = (two | three) & (m+diff > isqrt(x)) & (m+diff <= x)
            n = m[ok]+diff
            q = least[n]
            c = weights[p[ok]]
            d = 1.+three[ok]
            loss = (q > y) & (q <= z)
            rough = (q == 0) | (q > z)
            e = d*marks[n]
            l = c*loss
            E += e.sum()
            L += l.sum()
            C0 += c[rough | loss].sum()
            F += e.sum()+d[marked_two[n]].sum()
            overlap += np.minimum(e, l).sum()
            positive += np.maximum(e-l, 0).sum()
            negative += np.maximum(l-e, 0).sum()
            pairs += np.count_nonzero(loss & (marks[n] > 0))

            selected = marked_two[m[ok]]
            a = selected & rough
            ap += np.count_nonzero(a & (q == 0))
            ga += (1-c[a]).sum()
            nu += np.count_nonzero(rough & two[ok] & ~selected)
            g2 += (1-c[rough & two[ok]]).sum()
            cu += c[rough & two[ok] & ~selected].sum()
            ct += c[rough & three[ok]].sum()
            j = np.flatnonzero(a & (q > z))
            u = n[j]//q[j]
            u = u[least[u] > 0]
            four = np.count_nonzero(least[u//least[u]])
            aq += four
            at += len(u)-four
            if verify:
                for v, nm in zip(n, marks[n]):
                    vs = trial(int(v))
                    assert len(vs) <= 4 or min(vs) <= z
                    hits = 0
                    for prime in set(vs):
                        others = vs.copy()
                        others.remove(prime)
                        if (z < prime <= high and len(others) >= 2 and
                                min(others)**14*prime**2 > x):
                            hits += 1
                    assert hits == nm
                    assert marked_two[v] == (len(vs) == 2 and z < vs[0] <= high)
    assert abs(E-positive-overlap) < 1e-7
    assert abs(L-negative-overlap) < 1e-7
    assert abs((E-L)-(F-C0+ap+aq-ga+cu+ct-at)) < 1e-7
    V = ap-at-g2+ct
    assert abs((E-L)-(F-C0+V+nu+aq)) < 1e-7
    series = prod(p*(p-(1 if p == 2 else 2))/(p-1)**2 for p in ps)
    scale = 2*series*x/log(x)**2
    return np.array([E, L, overlap, pairs, E-L, F-C0, ap+aq-ga+cu+ct-at, V])/scale


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("X", nargs="*", type=int)
    args = parser.parse_args()
    for x in (729, 3125, 15625, 46656, 117649):
        audit(x, verify=True)
    print("Trial factorizations, local cancellation and row identity verified.")
    print("X  E  L0  paid  marked-loss  E-L0  F-C0  remainder  V")
    for x in args.X:
        print(x, *(f"{v:.6f}" for v in audit(x)))
