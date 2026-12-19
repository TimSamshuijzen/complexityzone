"""Direct gap-two check of SEMIPRIME_PAIRING.md with O(X) memory."""
from argparse import ArgumentParser
from math import e, isqrt, log, prod

import numpy as np

from fifth_root import classify, trial
from survival import primes_through


def audit(x, verify=False):
    if not 729 <= x <= 10**8:
        raise ValueError("this in-memory check uses 729 <= X <= 10^8")
    ps = primes_through(isqrt(x))
    # Zero in spf means prime on arguments >= 2. x is small enough for uint16.
    spf = np.zeros(x+1, dtype=np.uint16)
    for p in reversed(ps):
        spf[p*p::p] = p
    weights = np.zeros(isqrt(x)+1)
    w = 1.
    for p in ps:
        if p**6 > x:
            weights[p] = w
            w *= (p-2)/(p-1)
    fifth = max(p for p in ps if p**5 <= x)
    block = max(p for p in ps if log(p)*(1+e) <= log(x))
    initial = max((p for p in ps if p**14 <= x), default=1)
    # Pairs in either orientation, and g weighted on the first member only.
    counts = np.zeros((5, 5), dtype=np.int64)
    moments = np.zeros((5, 5))
    full = lost = marks = excess = selected = outside = 0.
    # Work with starts in blocks to avoid extra arrays of size X.
    for start in range(isqrt(x)+1, x-1, 500_000):
        stop = min(x-1, start+500_000)
        n = np.arange(start, stop, dtype=np.int64)
        n = n[n % 2 == 1]

        def labels(m):
            p = spf[m]
            k = (p == 0).astype(np.int32)
            ii = np.flatnonzero(p > fifth)
            r = m[ii]//p[ii]
            t = spf[r]
            k[ii] = 2+(t > 0).astype(np.int32)
            jj = np.flatnonzero(t)
            k[ii[jj]] += spf[r[jj]//t[jj]] > 0
            return p, k

        left, right = labels(n), labels(n+2)
        for (p, k), (q, j) in ((left, right), (right, left)):
            active = (k == 2) | (k == 3)
            g = 2*weights[p]-1
            keep = (k > 0) & (j > 0)
            code = 5*k[keep]+j[keep]
            counts += np.bincount(code, minlength=25).reshape(5, 5)
            moments += np.bincount(code, weights=g[keep], minlength=25).reshape(5, 5)
            early = active & ((q == 0) | (q > initial))
            full += (1-g[early]).sum()
            lost += (1-g[early & (j == 0)]).sum()
            selected += np.count_nonzero((k == 2) & (p > block) & (j == 2) & (q > block))

    # Visit a shifted member once per eligible prime marker. The primality
    # condition on r is used only to tag which marks will be subtracted.
    for p in ps:
        if p <= fifth or p**200 > x**99:
            continue
        ymin = max((v for v in ps if v**14*p*p <= x), default=1)
        low = isqrt(x)//p+1
        r = np.arange(low | 1, x//p+1, 2, dtype=np.int64)
        t = spf[r]
        keep = ((t == 0) & (r >= p)) | (t > ymin)
        r, t = r[keep], t[keep]
        if verify:
            for z, h in zip(r, t):
                f = trial(int(z))
                assert (h == 0 and f == [z] and z >= p) or (h == f[0] and h > ymin)
        for shift in (-2, 2):
            a = p*r+shift
            ok = (a > isqrt(x)) & (a <= x)
            first, k = labels(a[ok])
            mass = (k == 2).astype(np.int64)+2*(k == 3)
            marks += mass.sum()
            excess += mass[t[ok] > 0].sum()
            if p > block:
                below = (t[ok] > 0) & (t[ok] <= fifth)
                outside += (np.count_nonzero(below & (k == 2) & (first > block))
                            -np.count_nonzero(below & (k == 1)))
    N, G = counts/2, moments/2
    assert np.array_equal(N, N.T)
    A = N[2].sum()/2-G[2:4].sum()
    J = sum((N[i, 1]+N[i, 3]-N[i, 2]-N[i, 4])*weight
            for i, weight in ((2, 0.5), (3, 1)))
    correction = G[2, 4]+N[3, 4]+G[3, 4]-N[3, 3]+G[3, 3]
    R = (N[2, 1]+N[3, 1]-G[2, 1]-G[3, 1]-G[2, 2]-G[2, 3]-G[3, 2])
    assert abs(R-(A+J+correction)) < 1e-7
    H = N[3, 3]-G[3, 3]+N[2, 4]-G[2, 4]+N[3, 4]-G[3, 4]
    unmarked = N[2, 2]+2*N[2, 3]-(marks-excess)/2
    assert unmarked >= 0
    assert abs(R-((full-marks+excess-lost)/2-H-unmarked)) < 1e-7
    if verify:
        tab, (_, _, us, _, d2), _ = classify(x, block=307, verify=True)
        assert np.array_equal(N*2, tab+tab.T)
        assert abs(R-float(us-d2)) < 1e-8
        actual = sum(1 for n in range(isqrt(x)+1, x-1)
                     if all(len(l) == 2 and l[0] > block
                            for l in (trial(n), trial(n+2))))
        assert actual*2 == selected
    series = prod(p*(p-(1 if p == 2 else 2))/(p-1)**2 for p in ps)
    scale = series*x/log(x)**2
    return np.array([selected/2, outside/2, A, J, correction, R])/scale


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("X", nargs="*", type=int)
    args = parser.parse_args()
    for x in (729, 3124, 3125, 15625, 46656):
        audit(x, verify=True)
    print("Both score identities and the selected semiprime block checked.")
    print("X  block  outside-difference  A  J  correction  R")
    for x in args.X:
        print(x, *(f"{v:.6f}" for v in audit(x)))
