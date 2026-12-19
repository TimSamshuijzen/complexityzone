"""Finite signed counts for SHORT_PAIRS.md at the sharp square-root split."""
from argparse import ArgumentParser
from math import isqrt, log, prod

import numpy as np

from balanced_transfer import projection
from large_divisor import least_table
from survival import primes_through


def audit(x):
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
    totals = np.zeros(9)
    samples = np.zeros((2, 3), dtype=np.int64)

    def visit(n, u, factors):
        if not len(n):
            return
        original, _, top = projection(n, least, L, x <= 2500)
        assert np.all(top*top < n)
        normal = np.log(n)/L
        coords = np.log(np.array(factors))/np.log(n)
        a, b, c = coords[:3]
        three = len(factors) == 3
        star = np.zeros(len(n), dtype=bool)
        if three:
            linear = np.ones(len(n))
            raw = 2*(a*b+a*c+b*c)
        else:
            d = coords[3]
            star = factors[0]*factors[3] < factors[1]*factors[2]
            linear = np.where(star, -2*a, 2*d-1)
            raw = np.where(star, -2*a*(1-a), -2*(a*b+a*c+b*c))
        assert np.allclose(raw*normal**2, original, atol=1e-12, rtol=0)
        # Sum over the common long semiprime h, using its short complement.
        pairs = np.zeros(len(n))
        count = np.zeros(len(n), dtype=int)
        for i in range(len(factors)):
            for j in range(i+1, len(factors)):
                h = factors[i]*factors[j]
                above = h > n//h
                count += above
                if three:
                    pairs += above*2*coords[i]*coords[j]
                else:
                    k, l = [r for r in range(4) if r not in (i, j)]
                    pairs -= above*2*coords[k]*coords[l]
        assert np.all(count == 3)
        assert np.allclose(pairs, raw, atol=1e-12, rtol=0)
        slack = (2/3 if three else 3/4)*linear-raw
        assert np.all((slack >= -1e-12) & (slack <= 1/6+1e-12))
        s = np.where(b-a <= c-b, c, a)
        t = a+b+c-s
        grouped = 2*s*t+t*t/2
        loss = np.minimum(b-a, c-b)**2/2
        signed = u*normal**2
        if not three:
            grouped = np.where(star, -2*a*(1-a), -grouped)
            loss = np.where(star, 0, -loss)
        assert np.allclose(grouped-loss, raw, atol=1e-12, rtol=0)
        kind = np.zeros(len(n), dtype=int) if three else np.where(star, 1, 2)
        np.add.at(samples, ((u < 0).astype(int), kind), 1)
        for k in range(3):
            totals[k] += (u*original)[kind == k].sum()
        change = -loss*signed
        totals[3:] += [(signed*grouped).sum(), np.maximum(change, 0).sum(),
                       np.maximum(-change, 0).sum(), (signed*linear*(2/3 if three else 3/4)).sum(),
                       (slack*np.maximum(signed, 0)).sum(), (slack*np.maximum(-signed, 0)).sum()]

    for start in range(low+1+(low % 2), x-1, 400000):
        v = np.arange(start, min(start+400000, x-1), 2, dtype=np.int64)
        for m, n in [(v, v+2), (v+2, v)]:
            p = least[m].astype(np.int64)
            q = m//np.maximum(p, 1)
            sign = ((p > y) & (p <= high)).astype(int)-(p <= z).astype(int)
            use = (p > 1) & (least[q] == 0) & (sign != 0)
            u = sign[use]*np.log(p[use])*np.log(q[use])/L**2
            n = n[use]
            rem = n.copy()
            factors = []
            for _ in range(3):
                r = least[rem].astype(np.int64)
                keep = (r > factors[-1]) if factors else (r > 1)
                n, u, r, rem = n[keep], u[keep], r[keep], rem[keep]
                factors = [f[keep] for f in factors]+[r]
                rem //= r
                if len(factors) >= 2:
                    ok = (least[rem] == 0) & (rem > r) & (rem*rem < n)
                    visit(n[ok], u[ok], [f[ok] for f in factors]+[rem[ok]])

    series = prod(p*(p-(1 if p == 2 else 2))/(p-1)**2 for p in ps)
    totals /= 2*series*x/L**2
    triple, star, triangle, group, gain, loss, slope, pos, neg = totals
    assert abs(triple+star+triangle-group-gain+loss) < 1e-11
    assert abs(triple+star+triangle-slope+pos-neg) < 1e-11
    if x >= 10**6:
        assert np.all(samples > 0)
    return totals


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("X", nargs="*", type=int)
    args = parser.parse_args()
    for x in (729, 1024, 2500):
        audit(x)
    print("X  triple  star  triangle  grouped  upward  downward  slope  pos  neg")
    for x in args.X:
        print(x, *(f"{v:.8f}" for v in audit(x)), flush=True)
