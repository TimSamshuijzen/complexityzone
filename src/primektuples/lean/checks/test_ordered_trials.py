"""Independent finite and rational checks for ORDERED_TRIALS.md."""
import csv
from fractions import Fraction as Q
from itertools import combinations
from math import isqrt, prod
from pathlib import Path

from test_absent_divisors import band
from test_switched_semiprimes import log_bound, up


def masses(steps):
    step = Q(1,15*steps)
    B = F = 0
    for k in range(steps):
        l = Q(1,3) + k*step
        r = l+step
        B += step*up(log_bound(r/(1-2*r))/(l*(1-l)))
    step = Q(1,10*steps)
    for k in range(steps):
        l = Q(2,5) + k*step
        r = l+step
        v = log_bound(4-5*l)/(l*(1-l))
        B += step*up(v)
        F += step*up(v*log_bound(5*r-1)/3)
    return B,F


def constants():
    # The integrands are bounded above separately on each subinterval.
    B, F = masses(8000)
    near, hits = band(Q(196, 100000))
    saving = Q(10, 3)*near - hits
    raw = 60*(B+F)
    signed = 40*(B+F) - 4*saving
    assert B+F < Q(333824, 10**6)
    assert saving > Q(755, 10**5)
    assert raw < Q(20030, 1000)
    assert signed < Q(13323, 1000)
    print("B, F, raw, signed upper sums", *(up(v) for v in (B, F, raw, signed)))


def finite(x, reference):
    # Sieve by all prime divisors, discarding squares as we go.
    X, u = x+2, 1
    while (u+1)**5 <= X:
        u += 1
    least = list(range(X+1))
    for p in range(2, isqrt(X)+1):
        if least[p] == p:
            for n in range(p*p, X+1, p):
                least[n] = min(least[n], p)

    def member(n):
        ps = []
        while n > 1:
            p = least[n]
            if p <= u or (ps and p == ps[-1]):
                return None
            ps.append(p)
            n //= p
        return ps

    def trials(ps):
        return [p for p in ps if p*p <= prod(ps)]

    def smaller(ps):
        # Complementary subsets give unordered binary factorizations.
        t = prod(ps)
        return [d for r in range(1,len(ps)) for subset in combinations(ps,r)
                if (d := prod(subset))**2 < t]

    def count(r, left, right):
        t = prod(right)
        ps = trials(right)
        ds = smaller(right)
        r['B'] += int(len(right) == len(ps) == 3)
        r['F'] += int(len(right) == 4)
        live = set()
        short_weight = 0
        for a in trials(left):
            def hit(f):
                return f*X < a*t

            def weight(f):
                return 3*int(hit(f) and a*f*f > X)

            short = [(p,q) for p,q in combinations(ps,2) if a*p*q <= X]
            short_weight += 2*len(short)
            cost = len(ps)*(len(ps)-1)-2*len(short)
            switches = [f for f in ds if hit(f) and
                        any(p*q == t//f for p,q in combinations(ps,2))]
            assert cost == 2*len(switches)
            assert all(a*f <= X for f in ds)
            W = sum(map(weight, ps))
            R = 0
            for p,q in short:
                e = t//(p*q)
                if q < e and e*e <= t:
                    R += max(0, 2*hit(p)+2*hit(q)-weight(q))
            D = 2*sum(hit(f) for f in ds if least[f] != f)
            assert cost <= W+R+D
            for f in switches:
                if all(p <= f for p in right if (t//f) % p == 0):
                    live.add(f)
            r['U'] += cost
            r['marks'] += W
            r['recovery'] += R
            r['composite'] += D
            r['semi_marks'] += W if len(right) == 2 else 0
        r['Q'] += len(live)
        return short_weight

    r = dict.fromkeys(reference[x].keys(), 0)
    r['x'] = x
    direct_short = 0
    for n in range(2,x+1):
        if least[n] > u and least[n+2] > u:
            l, h = member(n), member(n+2)
            if l and h:
                i,j = len(trials(l)), len(trials(h))
                A,B = len(smaller(l)), len(smaller(h))
                r['rows'] += 1
                r['N'] += int(len(l) == len(h) == 1)
                base = 3-2*(i+j)+i*(i-1)+j*(j-1)-A-B-A*B+2*(A*j+B*i)
                r['K'] += base-i*j*(i+j-2)
                direct_short += base-count(r,l,h)-count(r,h,l)
        if n in reference:
            r['end'] = n
            r['H'] = r['marks'] + r['recovery'] + r['composite']
            assert direct_short == r['K']+r['U']
            r['short'] = direct_short-r['H']
            assert r == reference[n], (r, reference[n])


def check_data():
    rows = {}
    with Path(__file__).with_name('ordered_trials.csv').open() as fo:
        for record in csv.DictReader(fo):
            r = {k:int(v) for k,v in record.items()}
            rows.setdefault(r['x'], {})[r['end']] = r
            assert r['U'] <= r['H'] == r['marks'] + r['recovery'] + r['composite']
            assert r['short'] == r['K']+r['U']-r['H']
            assert r['short'] <= r['K'] <= 3*r['N']
            assert r['U'] <= 9*(r['B']+r['F'])
            assert r['U']+r['K']-3*r['N'] <= 4*r['B']+2*r['Q']
    assert len(rows)==8
    for x, windows in rows.items():
        assert set(windows) == {x//2,x}
        if x <= 10**6:
            finite(x, windows)
    assert rows[10**8][10**8]['short'] == 60456
    assert rows[10**9][10**9]['short'] == -200123
    assert rows[10**9][5*10**8]['short'] == 2265799
    print("Checked all 16 rows and independently enumerated through 10^6")


if __name__ == "__main__":
    constants()
    check_data()
