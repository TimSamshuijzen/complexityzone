"""Gap-two pairs past the fifth root, with the original sixth-root weights."""
from argparse import ArgumentParser
from fractions import Fraction
from math import isqrt, log, prod

import numpy as np

from simultaneous_factors import intervals
from survival import primes_through


def trial(n):
    """Independent trial division, with multiplicity."""
    factors = []
    p = 2
    while p*p <= n:
        while n % p == 0:
            factors.append(p)
            n //= p
        p += 1
    if n > 1:
        factors.append(n)
    return factors


def classify(x, block=1_000_000, verify=False):
    """Count unordered types by Omega on sqrt(x) < n < n+2 <= x."""
    if x < 64 or block < 1:
        raise ValueError("use x >= 64 and a positive block size")
    ps, _, fifth = intervals(x)
    cut = next(i for i, p in enumerate(ps) if p**6 > x)
    stop = len(ps)
    # After removing the first factor the cofactor is at most x/ps[fifth].
    # A zero entry means prime for arguments >= 2.
    limit = x//ps[fifth]
    least = np.zeros(limit+1, dtype=np.int32)
    for p in reversed(primes_through(isqrt(limit))):
        least[p*p::p] = p

    prime = np.array(ps, dtype=np.int64)

    def lengths(members, indices):
        composite = indices < stop
        r = members[composite]//prime[indices[composite]]
        t = least[r]
        t2 = least[r[t > 0]//t[t > 0]]
        size = np.ones(len(indices), dtype=np.int32)
        size[composite] = 2 + (t > 0).astype(np.int32)
        size[np.flatnonzero(composite)[t > 0]] += (t2 > 0)
        return size

    # Store counts per least prime so the small checks can use exact weights.
    table = np.zeros((5, 5), dtype=np.int64)
    rows = np.zeros((5, stop), dtype=np.int64)
    actual = {}
    for start in range(isqrt(x)+1, x-1, block):
        size = min(block, x-1-start)
        first = np.full(size+2, stop, dtype=np.int32)
        for i in reversed(range(stop)):
            first[(-start) % ps[i]::ps[i]] = i
        hits = np.flatnonzero((first[:size] >= fifth) & (first[2:] >= fifth))
        a, b = first[hits], first[hits+2]
        k, j = lengths(start+hits, a), lengths(start+hits+2, b)
        lo, hi = np.minimum(k, j), np.maximum(k, j)
        table += np.bincount(5*lo+hi, minlength=25).reshape(5, 5)
        for indices in (a, b):
            active = indices < stop
            for row, subset in enumerate((lo == 1, lo > 1, (lo == 1) & (hi < 4),
                                          (lo > 1) & (hi < 4), (lo == 2) & (hi < 4))):
                rows[row] += np.bincount(indices[active & subset], minlength=stop)
        if verify:
            for n, i, l, f, g in zip(start+hits, a, b, k, j):
                actual[int(n)] = (int(f), int(g), int(i), int(l))

    num = Fraction if verify else float
    w = num(1)
    weights = {}
    single, double, short_u, short_d, semi_d = [num(int(row.sum())) for row in rows]
    double, short_d, semi_d = -double/2, -short_d/2, -semi_d/2
    for i in range(cut, stop):
        weights[ps[i]] = w
        u, d, us, ds, d2 = (int(z) for z in rows[:, i])
        single -= w*u
        double += w*d
        short_u -= w*us
        short_d += w*ds
        semi_d += w*d2
        w *= num(ps[i]-2)/(ps[i]-1)
    if verify:
        U = D = Us = Ds = D2 = moment = num(0)
        for n in range(isqrt(x)+1, x-1):
            factors = trial(n), trial(n+2)
            if any(f[0]**5 <= x for f in factors):
                continue
            k, j, a, b = actual.pop(n)
            assert [k, j] == [len(f) for f in factors] and max(k, j) <= 4
            assert [a, b] == [ps.index(f[0]) if len(f) > 1 else stop for f in factors]
            active = [weights[f[0]] for f in factors if len(f) > 1]
            moment += 1-sum(active)
            if len(active) == 1:
                U += 1-active[0]
                if max(k, j) < 4:
                    Us += 1-active[0]
            if len(active) == 2:
                D += sum(active)-1
                if max(k, j) < 4:
                    Ds += sum(active)-1
                    if min(k, j) == 2:
                        D2 += sum(active)-1
        assert D2 == semi_d
        assert not actual and (U, D, Us, Ds) == (single, double, short_u, short_d)
        assert U-D+int(table[1, 1]) == moment
    series = prod(num(p*(p-(1 if p == 2 else 2)))/(p-1)**2 for p in ps)
    return table, (single, double, short_u, short_d, semi_d), series


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("X", nargs="*", type=int)
    args = parser.parse_args()
    for x in (64, 117, 728, 729, 3124, 3125, 15625, 46656, 117649):
        classify(x, block=197, verify=True)
    print("Factor counts, weights and signs verified by trial division.")
    print("X  twins  double  short-double  U  D  B  B+twins  short-B  semiprime-test")
    for x in args.X:
        t, (U, D, Us, Ds, D2), series = classify(x)
        scale = series*x/log(x)**2
        vals = (t[1, 1], t[2:, 2:].sum(), t[2:4, 2:4].sum(),
                U, D, U-D, U-D+t[1, 1], Us-Ds, Us-D2)
        print(x, *(f"{v/scale:.6f}" for v in vals))
