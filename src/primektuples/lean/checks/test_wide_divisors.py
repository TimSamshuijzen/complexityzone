"""Outward rational bounds for WIDE_DIVISORS.md. Run from checks with python3 -B."""
from collections import Counter
import csv
from fractions import Fraction as Q
from math import isqrt
from pathlib import Path

from test_switched_semiprimes import log_bound, up

BOTTOM = Q(2, 5)
TOP = Q(7, 15)


def down(t):
    return -up(-t)


def log_lo(t):
    return log_bound(t, lower=True)


def linear_low(lo, hi):
    return 4*log_lo(5*lo/2-1)/hi


def pair_low(lo, hi):
    return log_lo(5*lo-1)/hi


def per_e(steps=400):
    # lambda(z) = 2(1+z)/3 + h. The coefficient K is decreasing.
    h = Q(1, 4500)
    width = 3*h/2
    assert width == Q(1, 3000)
    dz = (TOP-BOTTOM)/steps
    gap, fraction = 1, 1
    for i in range(steps):
        l = BOTTOM+i*dz
        r = l+dz
        a, b = 2*(1+l)/3+h, 2*(1+r)/3+h
        k0, k1 = b-r, a-l
        assert Q(51, 100) < k0 <= k1 < Q(54, 100)
        assert k1-Q(1, 5) < l and r < k0
        assert max(b/2, 2*b-1-l) < 3*l/2
        # The exponent of the size test for reflection has strict slack.
        assert 5*b < 3*(1+Q(1, 5)+l)
        lo = down(linear_low(a, b)*pair_low(k0, k1))
        z = b/2-3*r/4  # decreasing in the exponent of e
        assert 0 < z <= a/2-3*l/4 < Q(1, 5)
        hi = up(9*width/z**3)
        gap = min(gap, lo-hi)
        fraction = min(fraction, 1-hi/lo)
    assert gap > Q(185, 1000)
    assert fraction > Q(142, 1000)
    print('Uniform bounds for individual factors', gap, down(fraction))


def aggregate(steps=400):
    lam = Q(9781, 10000)
    w = Q(1, 20000)
    dz = w/steps
    total = 0
    for i in range(steps):
        l = TOP-w+i*dz
        r = l+dz
        k0, k1 = lam-r, lam-l
        assert 5*lam < 3*(1+Q(1, 5)+l)
        lo = linear_low(lam, lam)*(1+log_lo(5*l-1))/r
        z = lam/2-3*k1/4
        assert 0 < z <= lam/2-3*k0/4 < Q(1, 5)
        width = 3*lam/2-1-l
        assert 3*lam/2-1-r > Q(48, 100000)
        hi = 9*width/z**3
        assert lo > hi
        total += dz*down((lo-hi)*pair_low(k0, k1))
    assert 2*total > Q(22, 1000000)
    print('Aggregate bound for both signs', down(2*total))


def reverse_cost(steps=1000):
    """Integrate the full-size upper bound on reverse doubles and a supply lower bound."""
    half, third = Q(1, 2), Q(1, 3)
    dz = (TOP-BOTTOM)/steps
    supply = loss = worst = 0
    for i in range(steps):
        l = BOTTOM+i*dz
        r = l+dz
        supply += dz*down(pair_low(1-r, 1-l)*(1+log_lo(5*l-1))/r)
        b0, b = third+i*dz, third+(i+1)*dz
        a = 2*third-b
        f = log_bound((Q(4, 5)-b0)*(Q(3, 5)-b0)/Q(2, 25))/(b0*(1-b0))
        ratio = (half-a)/(half-b)
        log_hi = log_bound(ratio) if ratio <= 2 else log_bound(Q(2))+log_bound(ratio/2)
        g = 4*((half-a)*log_hi-a*log_lo(b/a))/(1-3*a)
        loss += dz*up(f*g)
        # Local bound after dividing by (7/15-z)^2. Here b0,b are
        # endpoints for 1/3+(7/15-z), and g/(b-1/3) bounds G/h.
        per_pair = linear_low(Q(1), Q(1))*pair_low(b0+Q(1, 5), b+Q(1, 5))
        worst = max(worst, up((g/(b-third))/(2*b0*Q(1, 5)*per_pair)))
    # Replacing 4 times this integral in the old signed upper bound.
    assert 4*supply > Q(752, 1000)
    supply = down(supply*linear_low(Q(1), Q(1)))
    assert supply > Q(304, 1000)
    assert loss < Q(38, 1000)
    assert 8*loss < supply
    assert worst < 116
    print('Quadratic bound at individual largest primes', worst)
    print('Per sign at full scale, supply and reverse doubles', supply, up(loss))


def check_pairs(row):
    """Factor consecutive odd numbers independently of the scan by c,d,e."""
    x = row['x']
    X = x+2
    u = row['u']
    assert u**5 <= X < (u+1)**5
    least = list(range(X+1))
    for p in range(2, isqrt(X)+1):
        if least[p] == p:
            for j in range(p*p, X+1, p):
                least[j] = min(least[j], p)

    def desc(n):
        ps = []
        ds = [1]
        m = n
        while m > 1:
            p = least[m]
            if p <= u or (ps and p == ps[-1]):
                return None
            ps.append(p)
            ds += [p*a for a in ds]
            m //= p
        small = [a for a in ds if 1 < a and a*a < n]
        splits = [(c, d, n//(c*d)) for c in ps for d in ps if c < d < n//(c*d) < c*d]
        assert len(splits) <= (0, 0, 1, 3)[len(ps)-1]
        return n, ps, small, splits

    check = Counter()
    witnesses = set()
    for n in range(3, x+1, 2):
        if min(least[n], least[n+2]) <= u:
            continue
        left, right = desc(n), desc(n+2)
        if not left or not right:
            continue
        i, j = sorted((len(left[1]), len(right[1])))
        cost = raw = signed = 0
        for (t, ps, small, splits), (m, qs, other, rev) in ((left, right), (right, left)):
            for c, d, e in splits:
                k = c*d
                hits = sum(a*k > X for a in other)
                cost += hits
                triple = len(ps) == 3
                remove = e**5 > X**2 and not hits
                if e**5 > X**2 and e**15 <= X**7:
                    check['eligible'] += 1
                    first = X//k+1
                    assert first > e and first**5 > X**2
                    room = first <= isqrt(m-1)
                    check['room'] += room
                    if remove:
                        check['absent'] += 1
                        check['absent_room'] += room
                        check['prime_e_absent'] += triple
                        safe = not triple or d**3*m*m <= X**3
                        check['safe'] += safe
                        double = (i == j == 3 and
                                  sum(a*p*q > X for a in small for p, q, _ in rev) == 2)
                        if double:
                            assert not safe and qs[2] < d and d*qs[0]*qs[1] > X
                            assert qs[0]*d*d > X and d**3 > X
                            witnesses.add((t, m))
                            check['exception'] += 1
                            remove = False
                        else:
                            check['credit'] += 1
                raw += int(not (remove and triple))
                signed += int(not remove)
        slack = {(1, 3): 1, (3, 4): 6, (4, 4): 36}.get((i, j), 0)
        assert cost <= raw+3*(i == j == 4)
        assert cost-slack <= signed
    for name in row:
        if name not in ('x', 'u', 'first_exception_t', 'first_exception_m'):
            assert check[name] == row[name], (x, name, check[name], row[name])
    witness = row['first_exception_t'], row['first_exception_m']
    assert witness in witnesses if witnesses else witness == (0, 0)
    print('Checked both orientations at', x, 'removable', check['credit'])


if __name__ == '__main__':
    per_e()
    aggregate()
    reverse_cost()
    with Path(__file__).with_name('wide_divisors.csv').open(newline='') as data:
        rows = {int(r['x']): {k: int(v) for k, v in r.items()} for r in csv.DictReader(data)}
    for x in (10**4, 10**5, 10**6):
        check_pairs(rows[x])
