"""Check the signed projection and both cutoffs in BALANCED_TRANSFER.md."""
from argparse import ArgumentParser
from math import isqrt, log, prod

import numpy as np

from fifth_root import trial
from large_divisor import least_table, mobius_halves
from survival import primes_through


def projection(n, least, L, verify):
    """For each p | n enumerate squarefree e | n/p. Include p | e."""
    full, half, largest = np.zeros(len(n)), np.zeros(len(n)), np.ones_like(n)
    rem = n.copy()
    factors = []
    while np.any(rem > 1):
        p = np.where(least[rem] == 0, rem, least[rem])
        largest = np.maximum(largest, p)
        rem //= p
        factors.append((p, rem % p == 0))
        while True:
            take = (p > 1) & (rem % p == 0)
            if not np.any(take):
                break
            rem[take] //= p[take]

    def visit(idx, d, val, mark, start):
        small = d*d <= n[idx]
        idx, d, val = idx[small], d[small], val[small]
        if not len(idx):
            return
        full[idx] += val
        half[idx] += val*(4*d*d <= n[idx])
        for j in range(start, len(factors)):
            p, repeated = factors[j]
            ok = (p[idx] > 1) & (p[idx]**2 <= n[idx]//(d*d))
            if j == mark:
                ok &= repeated[idx]
            if np.any(ok):
                visit(idx[ok], d[ok]*p[idx[ok]], -val[ok], mark, j+1)

    for i, (p, _) in enumerate(factors):
        idx = np.flatnonzero((p > 1) & (p*p <= n))
        visit(idx, p[idx], np.log(p[idx])*np.log(n[idx]//p[idx])/L**2, i, 0)
    if verify:
        for v, f, h, top in zip(n.tolist(), full, half, largest):
            ref = np.zeros(2)
            for d in range(1, isqrt(v)+1):
                if v % d:
                    continue
                for p in set(trial(d)):
                    e = trial(d//p)
                    if len(e) == len(set(e)):
                        k = (-1)**len(e)*log(p)*log(v//p)/L**2
                        ref += np.array([k, k*(4*d*d <= v)])
            assert top == max(trial(v))
            assert np.allclose([f, h], ref, atol=1e-12, rtol=0)
    return full, half, largest


def audit(x, verify=False):
    if not 729 <= x <= 10**8:
        raise ValueError("use 729 <= X <= 10^8")
    L = log(x)
    ps = primes_through(isqrt(x))
    least = least_table(x, ps)
    y = int(x**(1000/3501))
    assert y**3501 <= x**1000 < (y+1)**3501
    z = max(p for p in ps if p**5 <= x)
    high = max(p for p in ps if p**200 <= x**99)
    low = max(isqrt(x), y**3)
    totals = np.zeros(8)
    marked_count = 0

    def semis(v):
        p = np.where(least[v] == 0, v, least[v])
        q = v//p
        return p, ((q > 1) & (least[q] == 0))*np.log(p)*np.log(q)/L**2

    for start in range(low+1+(low % 2), x-1, 200000):
        v = np.arange(start, min(start+200000, x-1), 2, dtype=np.int64)
        for m, n in [(v, v+2), (v+2, v)]:
            p, w = semis(m)
            u = w*(((p > y) & (p <= high)).astype(int)-(p <= z).astype(int))
            take = u != 0
            n, u = n[take], u[take]
            if not len(n):
                continue
            _, wn = semis(n)
            lo, hi = mobius_halves(n, least, L, verify)
            f, h, top = projection(n, least, L, verify)
            big = top*top > n
            square = wn*(top*top == n)
            rho = lo+hi-2*wn
            # Three disjoint test intervals with nonempty support at small X.
            marked = (n % 3 == 0) & ((n % 5 == 0) | (n % 7 == 0)) & (
                (n % 11 == 0) | (n % 13 == 0) | (n % 17 == 0))
            marked_count += int(marked.sum())
            assert not np.any(wn[marked])
            assert np.allclose(f[big], wn[big], atol=1e-12, rtol=0)
            for proj in (f, h):
                tail = (f-proj)*big
                assert not np.any((tail != 0) & (4*(n//top)**2 <= n))
                bal = proj*~big
                rhs = 2*(tail-bal)+(2*proj-lo)+2*square+rho
                assert np.allclose(hi, rhs, atol=1e-12, rtol=0)
                unmarked_weight = proj-proj*marked+(tail-bal)*~marked+square
                assert np.allclose(wn, unmarked_weight, atol=1e-12, rtol=0)
            for i, value in enumerate((hi*big, hi*~big, f*~big, 2*f-lo,
                                       2*square+rho, h*~big, tail, 2*h-lo)):
                totals[i] += (u*value).sum()
    if x >= 100000:
        assert marked_count > 0
    series = prod(p*(p-(1 if p == 2 else 2))/(p-1)**2 for p in ps)
    totals /= 2*series*x/L**2
    a, b, full, delta, err, half, t, diff = totals
    assert abs(a+b+2*full-delta-err) < 1e-10
    assert abs(a+b+2*(half-t)-diff-err) < 1e-10
    return totals


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("X", nargs="*", type=int)
    args = parser.parse_args()
    for x in (729, 1024, 2500):
        audit(x, verify=True)
    projection(np.arange(3, 5000, 2), least_table(5000, primes_through(70)), log(5000), True)
    print("X  R_large  R_bal  Z_full  delta_full  powers  Z_half  tail_half  delta_half")
    for x in args.X:
        print(x, *(f"{v:.7f}" for v in audit(x)), flush=True)
