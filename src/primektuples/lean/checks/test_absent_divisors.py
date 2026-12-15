"""Run with python3 -B test_absent_divisors.py. Every inequality uses rational arithmetic."""
from fractions import Fraction as Q
from itertools import product
from math import gcd

from test_switched_semiprimes import integral_bounds, log_bound, up


def local(p):
    # Enumerate (a,b) mod p for both orientations. State 1 takes priority at 2.
    for eps in (2, -2):
        counts = [0, 0, 0]
        for a, b in product(range(p), repeat=2):
            counts[1 if a*b % p == 0 else 2 if (a*b+eps) % p == 0 else 0] += 1
        g, x, y = [Q(t, p*p) for t in counts]
        assert x == 2*Q(1, p)-Q(1, p*p)
        assert y == (0 if p == 2 else Q(p-1, p*p))
        funcs = [(1, 1, 1), (x/(1-x), -1, x/(1-x)), (y/((1-x)*g), 0, -1/(1-x))]
        for i, j in product(range(3), repeat=2):
            actual = sum(q*s*t for q, s, t in zip((g, x, y), funcs[i], funcs[j]))
            assert actual == (funcs[i][0] if i == j else 0)
        assert sum(row[0] for row in funcs) == 1/g


def band(eta, steps=400, primes_only=False):
    """Lower bound for B and upper bound for H on the given band."""
    dx = eta/steps
    B = H = 0
    for i in range(steps):
        l, r = i*dx, (i+1)*dx
        t0, t1 = Q(1, 2)+l, Q(1, 2)+r
        Dlow = log_bound(5*t0-1, lower=True)/t1
        Dhigh = log_bound(5*t1-1)/t0
        rholow = (1+log_bound(5*(1-t1)-1, lower=True))/(1-t0)
        if primes_only:
            rholow = 1/(1-t0)
        B -= dx*up(-Dlow*rholow)
        H += (r*r-l*l)/2*up(Dhigh*9/(Q(1, 8)-3*r/4)**3)
    return B, H


def certify():
    c = 4*log_bound(Q(3, 2), lower=True)
    for eta, frac in ((Q(1, 10000), Q(949, 1000)), (Q(97, 100000), Q(503, 1000))):
        B, H = band(eta)
        assert H < (1-frac)*c*B
        print('Band', eta, 'live >=', -up(-c*B), 'hits <=', up(H),
              'absent fraction >', frac)
    lower = c*B-H
    assert 2*lower > Q(362, 100000)
    B, H = band(Q(233, 100000))
    saving = 4*B-H
    assert saving > Q(1085, 100000)
    small, splits, four = integral_bounds(24000)
    assert lower/(4*splits) > Q(1244, 10**6)
    richert = 2*log_bound(Q(3, 2))
    before = 2*(small+4*splits+2*four*(4+2*richert))
    total = before-2*saving
    print('Lower bound on both signs', -up(-2*lower))
    print('Upper bound with linear sieve alone', up(before))
    print('Upper bound with band replacement', up(total))
    assert total < Q(3406, 1000)
    B3, H3 = band(Q(168, 100000), primes_only=True)
    paired = 8*splits + 3*richert*four - 2*(4*B3-H3)
    signed = 8*splits - 2*saving
    print('Upper bound for paired orientations', up(paired))
    print('Upper cost after restoring the known slack', up(signed))
    assert paired < Q(2934, 1000)
    assert signed < Q(2887, 1000)


def check_pairs(x):
    """Check both pointwise inequalities even after removing every permitted zero."""
    from math import isqrt
    X = x+2
    u = int(X**0.2)
    assert u**5 <= X < (u+1)**5
    least = list(range(X+1))
    for p in range(2, isqrt(X)+1):
        if least[p] == p:
            for j in range(p*p, X+1, p):
                least[j] = min(least[j], p)

    def desc(m):
        ds = [1]
        factors = []
        n = m
        while n > 1:
            p = least[n]
            if p <= u or (factors and factors[-1] == p):
                return None
            factors.append(p)
            ds += [p*d for d in ds]
            n //= p
        small = [d for d in ds if 1 < d and d*d < m]
        triples = [(c*d, m//(c*d)) for c in factors for d in factors
                   if c < d < m//(c*d)]
        assert (len(small), len(triples)) == [(0, 0), (1, 0), (3, 1), (7, 6)][len(factors)-1]
        return len(factors), small, triples

    count = raw = signed = long = 0
    for m in range(3, x+1, 2):
        if min(least[m], least[m+2]) <= u:
            continue
        left, right = desc(m), desc(m+2)
        if not left or not right:
            continue
        count += 1
        i, j = sorted((left[0], right[0]))
        cost = basic = restored = 0
        for (_, small, _), (kind, _, triples) in [(left, right), (right, left)]:
            for k, e in triples:
                hits = sum(a*k > X for a in small)
                cost += hits
                if e >= k:
                    assert hits == 0
                    continue
                remove = (e**15 > X**7 and hits == 0)
                basic += int(not (remove and kind == 3))
                restored += int(not remove)
        slack = {(1, 3): 1, (3, 4): 6, (4, 4): 36}.get((i, j), 0)
        A, B = len(left[1]), len(left[2])
        C, D = len(right[1]), len(right[2])
        assert int(i == j == 1) == 1-A-C+B+D+A*C-A*D-B*C+slack
        assert cost <= basic+3*(i == j == 4)
        assert cost-slack <= restored
        raw += basic+3*(i == j == 4)
        signed += restored
        long += cost
    print('Paired test', x, 'starts', count, 'long', long, 'raw cap', raw, 'signed cap', signed)
    return long


if __name__ == '__main__':
    for p in range(2, 60):
        if all(gcd(p, j) == 1 for j in range(2, p)):
            local(p)
    for x, expected in ((10**4, 8), (10**5, 78), (10**6, 662)):
        assert check_pairs(x) == expected
    certify()
