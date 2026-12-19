"""Group the actual two shifts by the common semiprime h in LONG_COFACTOR.md."""
from argparse import ArgumentParser
from math import exp, isqrt, log, prod
import numpy as np
from balanced_transfer import projection
from large_divisor import least_table
from survival import primes_through


def audit(x, extra=1, *, split=False, reference=False):
    if reference and (split or extra != 1):
        raise ValueError("the reference uses the unmodified quotient cutoffs")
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
    counts = np.zeros((2, keys)) if reference else None
    unweighted = np.zeros(2)
    direct, whole = np.zeros(2), np.zeros(2)
    bands = np.zeros(4)

    def split_at_five(m, p, q, weight):
        # Reconstruct the surviving k by removing divisors with a smaller
        # prime on ell. X^(1/24) is below 3 on this test range.
        assert x < 3**24 and np.all(p*q == m)
        rest = q.copy()
        found = np.zeros_like(q)
        while np.any(rest > 1):
            k = np.where(least[rest] == 0, rest, least[rest])
            ell = q//k
            test = (k > 1) & (ell > 1)
            assert np.all(p*k*ell == m)
            first = np.where(least[ell] == 0, ell, least[ell])
            holes = test & (first < k)
            take = test & ~holes
            assert np.all(k[take] <= ell[take])
            assert np.all(found[take] == 0)
            found[take] = k[take]
            rest //= k
            while True:
                again = (k > 1) & (rest % k == 0)
                if not again.any():
                    break
                rest[again] //= k[again]
        assert np.array_equal(found, least[q])
        # k >= 11 implies k^5 > sqrt(X) on the entire test range.
        early = (found > 0) & (p*np.minimum(found, 11)**5 <= isqrt(x))
        late = (found > 0) & ~early
        bands[0] += weight[early].sum()
        bands[1] += weight[late].sum()
        least_q = np.where(least[q] == 0, q, least[q])
        passed = np.minimum(least_q, 11)**5 > isqrt(x)//p
        assert np.array_equal(passed, ~early)
        bands[2] += weight[passed].sum()
        bands[3] += weight.sum()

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
            valid = (pos | neg) & (q > (1 if reference else p))
            composite = least[q] != 0
            # At these X both asymptotic sifting thresholds are below 3.
            assert exp(L*0.5/12) < 3
            valid &= ~composite | (least[q] > extra)
            wt = valid*np.log(p)*np.log(q)/L**2
            if split:
                signed = wt*projected*np.where(pos, 1, -1)
                split_at_five(m[valid], p[valid], q[valid], signed[valid])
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
        if reference:
            unweighted[k] += (-1)**k*projected.sum()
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
                if reference:
                    np.add.at(counts[k], key, weight[ok])
                for t in range(2):
                    for sign in range(2):
                        np.add.at(sums[t, sign, k], key, (anchor[t, sign]*weight)[ok])
        assert np.all(marks == 3)
        assert np.allclose(terms, (-1)**k*projected, atol=1e-12, rtol=0)

    low = int(x/L**20) if reference else max(isqrt(x), y**3)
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
    if reference:
        # 2 T_X, with C_2 rounded to the nearest binary64 value.
        scale = 4*0.6601618158468696*x/L**2
    sums /= scale
    signed = sums[:, 0]-sums[:, 1]
    result = signed[:, 0]-signed[:, 1]
    assert np.allclose(result.sum(axis=1), direct/scale, rtol=0, atol=1e-10)
    assert np.allclose(sums.sum(axis=(1, 2, 3)), whole/scale, rtol=0, atol=1e-10)
    match = sums.min(axis=(1, 2)).sum(axis=1)
    if reference:
        assert np.allclose(counts.sum(axis=1), unweighted, rtol=1e-11, atol=1e-10)
        n3, n4 = counts * (L/(2*x))
        main = (0.295-1000/3501)*(n3-n4)
        delta = result.sum(axis=0)-main
        assert np.isclose(delta.sum(), direct.sum()/scale-main.sum(), atol=1e-10, rtol=0)
        return n3.sum(), n4.sum(), main.sum(), delta.sum(), np.abs(delta).sum()
    if split:
        early, late, cut, all_q = bands/scale
        prime_q, composite_q = result.sum(axis=1)
        assert np.allclose([early+late, all_q-cut, cut-prime_q],
                           [composite_q, early, late], atol=1e-10, rtol=0)
        return prime_q, composite_q, early, late, cut
    return (*result.sum(axis=1), *match, np.abs(result.sum(axis=0)).sum())


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("X", nargs="*", type=int)
    parser.add_argument("--extra", type=int, default=1,
                        help="additional diagnostic exclusion on composite q")
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--split", action="store_true",
                        help="verify the least-factor split in LEAST_QUOTIENT.md")
    modes.add_argument("--reference", action="store_true",
                       help="compute the left side of LONG_COFACTOR.md (1)")
    args = parser.parse_args()
    for x in (729, 1024, 2500):
        audit(x, split=args.split, reference=args.reference)
    if args.reference:
        print("X  N3  N4  M*N  signed_error  absolute_error_by_h")
    elif args.split:
        print("X  prime_q  composite_q  early  late  sifted_at_5")
    else:
        print("X  prime_q  composite_q  common_prime  common_composite  absolute_by_h")
    for x in args.X:
        values = audit(x, args.extra, split=args.split, reference=args.reference)
        print(x, *(f"{v:.8f}" for v in values), flush=True)
