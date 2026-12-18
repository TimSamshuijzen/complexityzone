"""Numerical and exact checks for FORCED_PRIME.md, independent of Lean."""
from cmath import exp
from fractions import Fraction as Q
from math import gcd, pi, prod

from test_band_correlation import LOW, Z, log_bounds
from test_factor_contrast import MIN, exact_jf
from test_parity_sieve import X, prime


def constants():
    # The model is g E v(D) with D=1-A-B-E.
    g0, g1 = log_bounds(Z/LOW)
    intervals = [(Q('.201'), Q('.202')), (Q('.203'), Q('.204')), (LOW, Z)]
    dlo = 1-sum((b-a)/log_bounds(b/a)[0] for a, b in intervals)
    dhi = 1-sum((b-a)/log_bounds(b/a)[1] for a, b in intervals)
    assert Q('.39855') < dlo <= dhi < Q('.39859')
    left, right = Q('.394'), Q('.4031')

    def v(d, side):
        t = LOW*(d-MIN)/(MIN*(d-LOW))
        return (1+log_bounds(t, 35)[side])/d

    floor = Q('.03614')*v(Q('.39859'), 0)
    ceiling = Q('.03615')*(v(left, 1)+v(right, 1))/2
    assert Q('.03614') < g0 < g1 < Q('.03615')
    assert Q('.39855') == (left+right)/2
    assert Q('.2199') < floor < ceiling < Q('.2201')
    short = Q('.03615')*(Q('.074')-MIN)/(MIN*(left-MIN))
    assert Q('91.7')*short < Q('.09398') < Q('.094') < Q('92.7')*short
    assert Q('.2201')+Q('.094')+Q('4.442') == Q('4.7561')
    assert Q('.855')-Q('.2201')-Q('.094') == Q('.5409')
    assert Q('.2201')+Q('.0979')+Q('4.442') == Q('4.76')
    print('Comparison bounds', float(floor), float(ceiling))
    print('Short residual before and after centering',
          float(Q('92.7')*short), float(Q('91.7')*short))


def losses():
    # Units of 1/3000. Lean proves the continuous inequality.
    for delta in (3, 30, 60, 150):
        v = (3000-delta)//3
        for u in range(v+1):
            for m in (1200, 1212, 1218, 1440, 1500, 1800):
                loss = max(0, u+v-m)+max(0, u+v+m-3000)
                assert loss <= max(0, u-delta)
                assert -u+loss <= -min(u, delta)


def gcd_split():
    # A common factor may divide both groups or occur repeatedly.
    for d in range(1, 100):
        for x in range(1, 50):
            g = gcd(x, d)
            for y in range(1, 50):
                h = gcd(y, d//g)
                assert g*h == gcd(x*y, d)
                assert gcd(x//g, d//g) == gcd(y//h, d//(g*h)) == 1
                for a in (1, 5):
                    assert Q(a*x*y, d) == Q(a*(x//g)*(y//h), d//(g*h))


def witnesses():
    # Confirm the forced factor and the exact complementary product.
    for p, q, j, f, ell, s, r in (
        (12601, 41189, 102679, 1100381, 9907, 1, 48522611),
        (12601, 41203, 115783, 926851, 7507, 107, 568609),
        (12619, 45979, 111667, 880027, 8353, 31, 1804997),
    ):
        assert prime(p) and prime(q) and exact_jf(p, q, j, f)
        assert prime(ell) and prime(r) and ell**500 > 10**1929 and ell**5 <= X
        assert s == 1 or prime(s) and s**150 > X**11 and s**500 <= 10**1929
        assert r**5 > X
        assert prod([10501, 11617, ell, s, r])+2 == p*q*j*f


def unit_characters(d):
    # Extend characters along a chain of cyclic quotients of the unit group.
    group = {1 % d}
    characters = [{1 % d: 1}]
    for a in range(d):
        if gcd(a, d) != 1 or a in group:
            continue
        k = 1
        while pow(a, k, d) not in group:
            k += 1
        extensions = []
        for chi in characters:
            base = chi[pow(a, k, d)]**(1/k)
            for i in range(k):
                root = base*exp(2j*pi*i/k)
                extensions.append({x*pow(a, j, d) % d: chi[x]*root**j
                                   for x in group for j in range(k)})
        characters = extensions
        group = set(characters[0])
    assert len(characters) == len(group)
    return characters


def gauss():
    # Test the conductor coefficient and the fixed-shift character sum,
    # including imprimitive characters and powers of two.
    for d in range(1, 61):
        divisors = [r for r in range(1, d+1) if d % r == 0]
        for chi in unit_characters(d):
            def induced(r):
                values = {}
                for x, z in chi.items():
                    if abs(values.setdefault(x % r, z)-z) > 1e-8:
                        return False
                return True
            conductor = next(r for r in divisors if induced(r))
            def sq(h):
                return abs(sum(z*exp(2j*pi*h*x/d) for x, z in chi.items()))**2
            assert sq(1) < conductor+1e-7
            for h in (2, 122):
                assert sq(h) < d*gcd(h, d)+1e-7
    print('Character bounds checked through denominator 60.')


def additive_test():
    # Check the sign of the fixed shift with small finite grids.
    # This floating-point test is separate from the rational certificates.
    m = [9, 15, 21, 33, 39, 51, 65, 77]
    t = [11, 17, 22, 23, 35, 44, 49, 51, 67, 87]
    n = 211
    roots = [exp(2j*pi*i/n) for i in range(n)]
    def ft(a, k):
        return sum(roots[(k*x) % n] for x in a)
    corr = [ft(m,k)*ft(t,-k) for k in range(n)]
    small = {k for k in range(n) if any(
        abs(k*d-a*n)*n <= 5*n for d in range(1,6)
        for a in range(d+1) if gcd(a, d) == 1)}
    rest = set(range(n))-small
    assert small and rest
    def coeff(h, indices):
        return sum(corr[k]*roots[(h*k) % n] for k in indices)/n
    for h in range(-10,11):
        assert abs(coeff(h,small)+coeff(h,rest)-sum(x+h==y for x in m for y in t)) < 1e-10
    lhs = sum(abs(coeff(h,rest))**2 for h in range(n))
    assert abs(lhs-sum(abs(corr[k])**2 for k in rest)/n) < 1e-9
    print('Finite shifted transform and energy checked.')


if __name__ == '__main__':
    constants()
    losses()
    gcd_split()
    witnesses()
    gauss()
    additive_test()
