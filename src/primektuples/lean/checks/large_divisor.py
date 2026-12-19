"""Direct checks of LARGE_DIVISOR.md. Use Python 3 and NumPy."""
from argparse import ArgumentParser
from fractions import Fraction as Q
from math import isqrt, log, prod

import numpy as np

from fifth_root import trial
from semiprime_pairing_bound import log_lower
from survival import primes_through


def constants():
    main = 8*(Q("0.295")-Q(1000, 3501))
    assert Q("0.074938") < main < Q("0.074939")
    # Triple mass through a = 3.501. Left rectangles for log, right for 1/(u-1).
    mesh = 1000000
    i = np.arange(3*mesh, 3501*mesh//1000, dtype=np.int64)
    scale = 10**11
    lo = np.r_[0, np.cumsum(scale//(i+1-2*mesh))]
    mass = Q(int((lo[:-1]*mesh//(i+1-mesh)).sum()), mesh*scale)
    assert mass > Q("0.04677") and log_lower(Q(2501, 1000)) > Q("0.91669")
    assert 2*log_lower(Q(3, 2)) > Q("0.81093")
    exc = Q("0.02001")+Q("0.014892")
    f = log_lower(Q(2501*99, 1000*101))
    odd = Q("2.34734")*f-Q("3.26721")*Q("0.014892")
    assert odd > Q("2.05618") and odd-Q("3.26721")*Q("0.40610") > Q("0.72936")
    parity = Q("2.34734")*(Q("0.91669")+Q("0.04677"))/2-Q("3.26721")*exc
    sign = Q("0.81093")*Q("0.91669")-2*exc
    assert parity > Q("1.01675") and sign > Q("0.67356")
    assert Q("1.361138")-Q("0.074938") == Q("1.2862")
    print("Main term, triple mass lower, parity bound, sign bound",
          *(f"{float(t):.9f}" for t in (main, mass, parity, sign)))


def mobius_halves(n, least, L, verify):
    """Enumerate squarefree divisors via subsets of the distinct factors."""
    lo, hi = np.zeros(len(n)), np.zeros(len(n))
    if not len(n):
        return lo, hi
    rem = n.copy()
    factors = []
    while np.any(rem > 1):
        p = np.where(least[rem] == 0, rem, least[rem])
        factors.append(p)
        rem //= p
        while True:
            take = (p > 1) & (rem % p == 0)
            if not np.any(take):
                break
            rem[take] //= p[take]
    total = np.log(n)/2

    def add(idx, d, sign, first):
        val = sign*((total[idx]-np.log(d))/L)**2
        small = d*d <= n[idx]
        lo[idx] += val*small
        hi[idx] += val*~small
        for j in range(first, len(factors)):
            p = factors[j][idx]
            ok = p > 1
            if not np.any(ok):
                break
            add(idx[ok], d[ok]*p[ok], -sign, j+1)

    add(np.arange(len(n)), np.ones_like(n), 1, 0)
    if verify:
        for v, small, large in zip(n, lo, hi):
            halves = [0., 0.]
            for d in range(1, int(v)+1):
                if v % d:
                    continue
                ps = trial(d)
                if len(ps) == len(set(ps)):
                    halves[int(d*d > v)] += (-1)**len(ps)*((log(v)/2-log(d))/L)**2
            assert np.allclose([small, large], halves, atol=1e-12, rtol=0)
            factors_v = trial(int(v))
            if factors_v[-1]**2 > v and len(set(factors_v[:-1])) >= 3:
                assert abs(large) < 1e-12
    return lo, hi


def least_table(x, ps):
    least = np.zeros(x+1, dtype=np.uint16)
    for p in reversed(ps):
        least[p*p::p] = p
    return least


def audit(x, verify=False):
    if not 729 <= x <= 10**8:
        raise ValueError("use 729 <= X <= 10^8")
    L = log(x)
    ps = primes_through(isqrt(x))
    y = int(x**(1000/3501))
    assert y**3501 <= x**1000 < (y+1)**3501
    z = max(p for p in ps if p**5 <= x)
    high = max(p for p in ps if p**200 <= x**99)
    least = least_table(x, ps)

    def classify(n):
        p = np.where(least[n] == 0, n, least[n])
        q = n//p
        r = np.where(least[q] == 0, q, least[q])
        semi = (q > 1) & (r == q)
        triple = (q > r) & (least[q//r] == 0)
        A = semi & (p > z) & (p <= high)
        B = semi & (p > y)
        T0 = triple & (p > y)
        w = semi*(np.log(p)/L)*(np.log(q)/L)
        even = semi | ((q > r) & ~triple)  # used only on the fifth-root sample
        return A, B, T0, w, p > z, even

    d0 = h0 = row = imbalance = exc = 0
    small = big = power = corner = slack = 0.
    low = max(isqrt(x), y**3)
    for start in range(low+1+(low % 2), x-1, 200000):
        v = np.arange(start, min(start+200000, x-1), 2, dtype=np.int64)
        left, right = classify(v), classify(v+2)
        for n, first, last in [(v+2, left, right), (v, right, left)]:
            a, b, t, w, _, _ = first
            an, bn, tn, wn, rough, even = last
            ab = a & bn
            h = np.count_nonzero(a & tn)
            h0 += h
            d0 += np.count_nonzero(ab)+3*h
            corner += (w*wn)[~a & ~bn].sum()
            slack += (1-16*w*wn)[ab].sum()
            active = (b | t) & rough
            row += active.sum()
            imbalance += 2*(active & even).sum()-active.sum()
            exc += (active & even & ~an).sum()

            u = w*(a.astype(int)-(~b).astype(int))
            take = u != 0
            l, r = mobius_halves(n[take], least, L, verify)
            small += (u[take]*l).sum()
            big += (u[take]*r).sum()
            power += (u[take]*(l+r-2*wn[take])).sum()
    assert abs(d0-(8*(small+big-power)+16*corner+slack+3*h0)) < 1e-7
    assert 2*d0 == row+imbalance-2*exc+4*h0
    assert corner >= 0 and slack >= -1e-10
    series = prod(p*(p-(1 if p == 2 else 2))/(p-1)**2 for p in ps)
    return np.array([d0, small, big, power, 16*corner, slack, 3*h0, imbalance])/(
        2*series*x/L**2)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("X", nargs="*", type=int)
    args = parser.parse_args()
    constants()
    test = 3*5*7*107
    mobius_halves(np.array([test]), least_table(test, primes_through(isqrt(test))), log(test), True)
    for x in (729, 1024, 2500):
        audit(x, verify=True)
    print("X  D0  small  large  power  16*corner  slack  3*H0  imbalance")
    for x in args.X:
        print(x, *(f"{v:.6f}" for v in audit(x)))
