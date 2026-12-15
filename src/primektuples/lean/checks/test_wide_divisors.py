"""Outward rational bounds for WIDE_DIVISORS.md. Run from checks with python3 -B."""
from fractions import Fraction as Q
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
        assert Q(1, 2) < k0 <= k1 < Q(54, 100)
        assert k1-BOTTOM < l and 2*b-1-l < 3*l/2
        # The exponent of the size test for reflection has strict slack.
        assert 5*b < 3*(1+BOTTOM+l)
        lo = down(linear_low(a, b)*pair_low(k0, k1))
        z = b/2-3*r/4  # decreasing in the exponent of e
        assert 0 < z < BOTTOM
        hi = up(9*width/z**3)
        gap = min(gap, lo-hi)
        fraction = min(fraction, 1-hi/lo)
    assert gap > Q(18, 100)
    assert fraction > Q(14, 100)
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
        assert 5*lam < 3*(1+BOTTOM+l)
        lo = linear_low(lam, lam)*(1+log_lo(5*l-1))/r
        z = lam/2-3*k1/4
        assert 0 < z < BOTTOM
        width = 3*lam/2-1-l
        assert width > 0
        hi = 9*width/z**3
        assert lo > hi
        total += dz*down((lo-hi)*pair_low(k0, k1))
    assert 2*total > Q(2, 100000)
    print('Aggregate bound for both signs', down(2*total))


if __name__ == '__main__':
    per_e()
    aggregate()
