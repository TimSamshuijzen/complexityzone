"""Arithmetic checks for ANCHORED_COMPLETIONS.md."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import gcd, isqrt, prod


def factors(n):
    factors_found = []
    p = 2
    while p*p <= n:
        while n % p == 0:
            factors_found.append(p)
            n //= p
        p += 1
    if n > 1:
        factors_found.append(n)
    return factors_found


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n)+1))


def pairs():
    # Small analogue with three or four residual prime factors.
    count = 0
    for g, m in product((5, 7, 11), (13*17*19, 17*23*29, 19*23*31)):
        rows = {}
        for x in range(101, 20000, 2):
            if (m*x-2) % g or not prime(x):
                continue
            u = (m*x-2)//g
            fac = factors(u)
            if 3 <= len(fac) <= 4 and min(fac) > 10:
                rows[x] = u
        for x, u in rows.items():
            for h in range(1, 6):
                y = x+2*g*h
                if y not in rows:
                    continue
                v = rows[y]
                assert v-u == 2*h*m and x*v-y*u == 4*h
                assert (v-u)//(2*h) == (g*u+2)//x == m
                assert gcd(x*v, y*u) == gcd(u, v) == 1
                count += 1
    assert count > 0
    print(f'{count} short determinants and exact reverse reconstructions checked.')


def eliminant():
    # Include movements in several coordinates and both signs.
    count = shared = 0
    for g in (3, 5, 7):
        for p, q, j in product((11, 13), (17, 19), (23, 29)):
            m = p*q*j
            for shift in product(range(-1, 2), repeat=4):
                if not any(shift):
                    continue
                n = prod(x+g*h for x, h in zip((p, q, j), shift))
                d = g*shift[3]
                if n == m and d == 0:
                    continue
                z = m*n*d+2*(n-m)
                assert z != 0
                for f in range(37, 140):
                    if (m*f-2) % g:
                        continue
                    a, b = m*f-2, n*(f+d)-2
                    assert z == m*b-n*a and z % gcd(a, b) == 0
                    shared += any(r != g for r in factors(gcd(a, b)))
                    count += 1
    assert shared > 0
    print(f'{count} eliminations including {shared} extra common-divisor cases.')


def windows():
    count = 0
    for weights in product((0, 1, 2), repeat=5):
        for k in range(1, 9):
            bins = [range(max(0, j+1-k), min(j+1, len(weights)))
                    for j in range(len(weights)+k-1)]
            mass = [sum(weights[i] for i in indices) for indices in bins]
            diag = sum(sum(weights[i]**2 for i in r) for r in bins)
            cross = 2*sum(max(0, k-j+i)*weights[i]*weights[j]
                          for i, j in combinations(range(len(weights)), 2))
            assert sum(mass) == k*sum(weights)
            assert sum(x*x for x in mass) == diag+cross
            assert sum(mass)**2 <= len(bins)*(2*sum(mass)+cross)
            count += 1
    print(f'{count} window and diagonal checks, including double representations.')


def pruning():
    # Weighted, overlapping fibres with independent costs.
    weights = (1, 2, 1, 1, 1, 2, 1, 2)
    fibres = [(set(indices), cost) for indices, cost in (
        ((0, 1, 2), 3), ((1, 2, 3), 4), ((0, 3, 4), 2),
        ((4, 5, 6, 7), 5), ((5, 6), 3), ((7,), 3))]
    for chosen in product((0, 1), repeat=len(fibres)):
        tests = [f for f, flag in zip(fibres, chosen) if flag]
        kept = set(range(len(weights)))

        def mass(indices):
            return sum(weights[i] for i in indices)

        while True:
            bad = next((f for f, c in tests if f & kept and mass(f & kept) < c), None)
            if bad is None:
                break
            kept -= bad
        assert mass(kept) >= sum(weights)-sum(c for f, c in tests)
        assert all(not f & kept or mass(f & kept) >= c for f, c in tests)
    print('All 64 selections of overlapping deletion tests checked.')


def sieve_and_constants():
    # Root counts in the two successive upper sieves.
    for r in (5, 7, 11, 13, 17, 19, 23):
        for h in range(1, 2*r+1):
            b, p, a = 29, 31, 37*41
            y = p+2*b*h
            c = sum(x*(x+2*b*h) % r == 0 for x in range(r))
            assert c == (1 if h % r == 0 else 2)
            if y % r:
                c = sum(x*(p*a*x-2)*(y*a*x-2) % r == 0 for x in range(r))
                assert c == (2 if h % r == 0 else 3)
    assert Q(1, 202) > Q('.0049') and Q(1, 204) > Q('.0049')
    assert Q('.316')/(2*Q('.0049')) < 33
    assert Q('.316')*Q('.037')/(2*Q('.0049')**2) < 250
    h = Q('.3139')
    assert h*(h-Q(2*33, 40000)) > Q('.09801')
    assert h*h > Q('.09853')
    assert 33*Q('.0029') + Q('.002') < Q('.09801')
    assert 4*Q('.0784')+4*(34+34+250)*Q('2.1')/20000000+Q('.00015') < h
    assert Q('.07')+Q(1, 300) == Q(11, 150) < Q('.293')-Q('.204')
    print('Local sieve roots, deletion costs and both correlation thresholds checked.')


if __name__ == '__main__':
    pairs()
    eliminant()
    windows()
    pruning()
    sieve_and_constants()
