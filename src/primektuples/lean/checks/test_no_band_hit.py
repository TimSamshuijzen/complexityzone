"""Rational bounds and finite examples for NO_BAND_HIT.md."""
from fractions import Fraction as Q
from functools import lru_cache
from math import comb, prod

from test_band_correlation import LOW, Z, log_bounds
from test_factor_contrast import MIN, exact_jf
from test_parity_sieve import X, prime, subsets

N = 100
SCALE = 10**8
MASS = Q(92, 100)
D = Q(2169, 10000)
NEAR_D = Q(2279, 10000)
RHO = Q(553, 2)
OMEGA = Q(568, 1000)


def lower(level, beta=MIN):
    assert 2*beta < level <= 4*beta
    return 2*log_bounds(level/beta-1)[0]/level


def upper(pivot, end, multiplier):
    assert LOW < end < pivot
    ratio = end*(pivot-LOW)/(LOW*(pivot-end))
    return multiplier*log_bounds(ratio, 20)[1]/pivot


@lru_cache(maxsize=None)
def cell_units(pivot, end, changed):
    if pivot <= end:
        return 0
    lo = lower(NEAR_D if changed else D)
    cost = upper(pivot, end, 2 if changed else 1)
    return max(0, (lo-cost)*SCALE//1)


def grid(end, changed=False):
    a0 = Q(190 if changed else 201, 1000)
    p0 = Q(205, 1000)
    width = Q(1, 1000)
    # Minimum fraction of the limiting mass compared with uniform area.
    assert a0/(a0+width)*p0/(p0+width)*Q(294, 315) > MASS
    total = 0
    for i in range(1, N+1):
        a = a0+width*i/N
        for j in range(1, N+1):
            p = p0+width*j/N
            d = NEAR_D if changed else D
            h = Q(1, 4)-a
            assert 0 < h < a and 0 < d-h < a
            assert 2*p+a+h+2*(d-h) < 1
            assert 2*p+5*(a+h)+2*(d-h) < 2
            pivot = 1-2*p-2*a if changed else (1-2*p-a)/2
            if pivot > end:
                for e in [LOW, end]:
                    m, n = max(a, e), min(a, e)
                    k = 1-2*p-m-2*n
                    assert k == (pivot-e)*(1 if changed else 2)
                    assert 0 < k < MIN and m+k < Q(1, 4)
                    assert 2*p+5*(m+k)+2*n < 2
            total += cell_units(pivot, end, changed)
    return MASS*total/(N*N*SCALE)


def bounds():
    assert lower(D) > Q(6194, 1000)
    assert lower(NEAR_D) > Q(6543, 1000)
    assert upper(Q(194485, 10**6), Q(194, 1000), 1) < Q(612, 100)
    for end, floor in [(1933, '2.17'), (1934, '1.45'), (1935, '.89'),
                       (1939, '.009'), (1940, '.00001')]:
        result = grid(Q(end, 10000))
        assert result > Q(floor)
        print(f'Original, endpoint {end}/10000: lower bound {float(result):.9f}')
    nearby = grid(Z, True)
    assert nearby > Q(20, 100)
    print(f'Changed a interval, full band: lower bound {float(nearby):.9f}')
    coeff = RHO*OMEGA/MIN
    assert lower(D)-coeff*Q(28, 10000) > Q(19, 100)
    assert log_bounds(Z/Q(19945, 100000))[1] < Q(28, 10000)
    assert log_bounds(Z/LOW)[1] < Q(3615, 100000)
    assert log_bounds(Z/Q(1933, 10000))[1] < Q(3408, 100000)
    assert log_bounds(Z/Q(1934, 10000))[1] < Q(3356, 100000)
    for base, reciprocal, target in [('6.194', '.03615', '4.79'),
                                      ('2.17', '.03408', '.92'),
                                      ('1.45', '.03356', '.24')]:
        assert Q(base)-coeff*Q(reciprocal)**2/2 > Q(target)
    assert OMEGA/MIN*Q('.03615') < Q('.28')
    # The next two comparisons check main terms only.
    assert upper(Q(406, 2000), Z, 1) < Q('6.159')
    assert lower(Q('.2189'))-upper(Q('.4059')/2, Z, 1) > Q('.046')
    assert 2*Q('.20501')+Q('.20101')+Q('.4059') < Q('1.017')
    assert 2*Q('.20501')+2*Q('.20101')+2*Q('.2189') < Q('1.25')


def samples():
    # The same two primes divide t-2 in all three rows.
    a, b = 10501, 11617
    assert prime(a) and X**201 < a**1000 < X**202
    assert prime(b) and X**203 < b**1000 < X**204
    rows = [
        (12601, 39983, 152077, 777173, [467, 877, 1191847], set()),
        (12601, 41189, 102679, 1100381, [9907, 48522611], {9907}),
        (12671, 58043, 148781, 478871, [73, 97, 7433, 8161], {7433, 8161}),
    ]
    for p, q, j, f, factors, expected in rows:
        assert prime(p) and prime(q) and exact_jf(p, q, j, f)
        c = prod(factors)
        assert p*q*j*f == a*b*c+2
        assert all(prime(r) and r**150 > X**11 for r in factors)
        hits = {r for r in factors if r**500 > 10**1929 and r**5 <= X}
        assert hits == expected
        print(f'c = {c}, hits {sorted(hits)}')


def finite():
    # Test every decomposition into early, late and untested primes.
    B = {3, 5, 7, 11, 13}
    for V in subsets(B):
        for A in subsets(B-V):
            for divisors in subsets(B):
                early, late = divisors & A, divisors & V
                full = early | late
                absent = int(not full)
                single = int(len(full)==1 and full <= V)
                assert int(not early) <= absent+single+comb(len(late), 2)
                assert len(full)+absent <= 1+comb(len(full), 2)
                # Lower and upper tests need only be one-sided.
                for rough in (0, 1):
                    lower_test = rough-Q(1, 7)
                    upper_cost = sum(rough+Q(1, r) for r in full)
                    assert lower_test-upper_cost <= rough*absent


if __name__ == '__main__':
    bounds()
    finite()
    samples()
    print('Checked the no-hit and single-hit reductions.')
