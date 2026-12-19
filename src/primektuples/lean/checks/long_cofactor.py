"""Group the actual two shifts by the common semiprime h in LONG_COFACTOR.md."""
from argparse import ArgumentParser
from math import exp, isqrt, log, prod
import numpy as np
from balanced_transfer import projection
from large_divisor import least_table
from survival import primes_through


def audit(x, extra=1):
    if not 729 <= x <= 10**8 or not 1 <= extra <= isqrt(x):
        raise ValueError("use 729 <= X <= 10^8 and 1 <= extra <= sqrt(X)")
    ps = primes_through(isqrt(x))
    L = log(x)
    least = least_table(x, ps)
    y = int(x**(1000/3501))
    assert y**3501 <= x**1000 < (y+1)**3501
    z = max(p for p in ps if p**5 <= x)
    high = max(p for p in ps if p**200 <= x**99)
    tiny = exp(L**0.3)
    ix = np.zeros(isqrt(x)+1, dtype=np.int64)
    ix[ps] = np.arange(len(ps))
    keys = len(ps)*(len(ps)-1)//2
    # Anchor quotient prime/composite, +/- anchor, r prime/semiprime, h.
    sums = np.zeros((2, 2, 2, keys))
    direct, whole = np.zeros(2), np.zeros(2)

    def visit(m, n, factors):
        if not len(n):
            return
        assert np.all(np.abs(m-n) == 2)
        k = len(factors)-3
        projected = projection(n, least, L, x <= 2500)[0]
        anchor = np.zeros((2, 2, len(m)))
        # Count every eligible prime p|m once, with q=m/p on the original pair.
        rem = m.copy()
        while np.any(rem > 1):
            p = np.where(least[rem] == 0, rem, least[rem])
            q = m//p
            pos = (p > y) & (p <= high)
            neg = (p > tiny) & (p <= z)
            valid = (pos | neg) & (q > p)
            composite = least[q] != 0
            # At these X both asymptotic sifting thresholds are below 3.
            assert exp(L*0.5/12) < 3
            valid &= ~composite | (least[q] > extra)
            wt = valid*np.log(p)*np.log(q)/L**2
            for j, mask in enumerate((pos, neg)):
                anchor[0, j] += wt*mask*~composite
                anchor[1, j] += wt*mask*composite
            rem //= p
            while True:
                use = (p > 1) & (rem % p == 0)
                if not use.any():
                    break
                rem[use] //= p[use]
        direct[:] += ((anchor[:, 0]-anchor[:, 1])*projected).sum(axis=1)
        whole[:] += (anchor.sum(axis=1)*np.abs(projected)).sum(axis=1)
        terms = np.zeros(len(n))
        marks = np.zeros(len(n), dtype=int)
        for i in range(len(factors)):
            for j in range(i+1, len(factors)):
                a, b = factors[i], factors[j]
                h = a*b
                r = n//h
                ok = h > r
                assert np.all((b*b < n) & (b < a*r)) and np.all(h*r == n)
                marks += ok
                if k == 0:
                    assert np.all(least[r] == 0)
                    weight = 2*np.log(a)*np.log(b)/L**2
                else:
                    s = least[r].astype(np.int64)
                    assert np.all(s > 1) and np.all(least[r//s] == 0)
                    weight = 2*np.log(s)*np.log(r//s)/L**2
                terms += ok*weight
                key = ix[b[ok]]*(ix[b[ok]]-1)//2+ix[a[ok]]
                for t in range(2):
                    for sign in range(2):
                        np.add.at(sums[t, sign, k], key, (anchor[t, sign]*weight)[ok])
        assert np.all(marks == 3)
        assert np.allclose(terms, (-1)**k*projected, atol=1e-12, rtol=0)

    low = max(isqrt(x), y**3)
    for start in range(low+1+low%2, x+1, 200000):
        n = np.arange(start, min(start+200000, x+1), 2, dtype=np.int64)
        rem, factors = n.copy(), []
        for _ in range(3):
            p = least[rem].astype(np.int64)
            keep = (p > factors[-1]) if factors else (p > 1)
            n, rem, p = n[keep], rem[keep], p[keep]
            factors = [f[keep] for f in factors]+[p]
            rem //= p
            if len(factors) >= 2:
                ok = (rem > p) & (least[rem] == 0) & (rem*rem < n)
                for shift in (-2, 2):
                    use = ok & (n+shift > low) & (n+shift <= x)
                    visit(n[use]+shift, n[use], [f[use] for f in factors]+[rem[use]])

    scale = 2*prod(p*(p-(1 if p == 2 else 2))/(p-1)**2 for p in ps)*x/L**2
    sums /= scale
    signed = sums[:, 0]-sums[:, 1]
    result = signed[:, 0]-signed[:, 1]
    assert np.allclose(result.sum(axis=1), direct/scale, rtol=0, atol=1e-10)
    assert np.allclose(sums.sum(axis=(1, 2, 3)), whole/scale, rtol=0, atol=1e-10)
    match = sums.min(axis=(1, 2)).sum(axis=1)
    return (*result.sum(axis=1), *match, np.abs(result.sum(axis=0)).sum())


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("X", nargs="*", type=int)
    parser.add_argument("--extra", type=int, default=1,
                        help="additional diagnostic exclusion on composite q")
    args = parser.parse_args()
    for x in (729, 1024, 2500):
        audit(x)
    print("X  prime_q  composite_q  common_prime  common_composite  absolute_by_h")
    for x in args.X:
        print(x, *(f"{v:.8f}" for v in audit(x, args.extra)), flush=True)
