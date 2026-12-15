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


if __name__ == '__main__':
    for p in range(2, 60):
        if all(gcd(p, j) == 1 for j in range(2, p)):
            local(p)
    certify()
