"""Exact local factors and smooth-cutoff calculations for PROFILE_BIAS.md."""
from fractions import Fraction as Q
import unittest

from test_quarter_factors import divisors, mobius_power, powers


def shape(x):
    if x <= 0:
        return Q(1)
    if x >= 1:
        return Q(0)
    return 1-35*x**4+84*x**5-70*x**6+20*x**7


def diagonal(r, c):
    # Polynomials in z=x/r on [0,1]. h(z)=A'(rz), k(z)=A''(rz).
    h = {3: -140/r, 4: 420/r, 5: -420/r, 6: 140/r}
    k = {j-1: j*a/r for j, a in h.items()}

    def moment(j, f, g):
        return r**(j+1)*sum(a*b/(i+l+j+1) for i, a in f.items() for l, b in g.items())

    e = moment(1, k, k)
    d = moment(2, k, k)
    f = moment(0, h, h)
    q = (c*e+d+2*moment(1, h, k))/2
    return q, e, d, f


class ProfileTests(unittest.TestCase):
    def test_splitting(self):
        for d in range(1, 1500):
            if any(k > 1 for k in powers(d).values()):
                continue
            for u in divisors(d):
                v = d//u
                direct = mobius_power(d, 1)*mobius_power(u, 2)*len(divisors(v))
                self.assertEqual(direct, len(divisors(u))*mobius_power(v, 2))

    def test_diagonal_integral(self):
        c = Q(24, 100)
        for r in (Q(1, 100), Q(1, 150), Q(1, 250)):
            q, e, d, f = diagonal(r, c)
            self.assertEqual(2*q, c*e+d-f)
            self.assertLessEqual(f, r*e)
            self.assertGreaterEqual(r*r*e, 2)
            self.assertGreaterEqual(q, (c-r)/r**2)
            self.assertGreaterEqual(q*q+2*q, 5294600)

    def test_square_outside_strip(self):
        # A weight on the divisors is enough for the finite identity.
        # Use a rational variable to avoid any cutoff rounding.
        t = 5
        a = {d: shape(Q(d-1, t-1)) for d in range(1, t+1)}
        positive = 0
        for m in range(500, 30000):
            if min(powers(m)) > t or any(k > 1 for k in powers(m).values()):
                continue
            w = int(m**.62)
            ds = divisors(m)
            if any(d*w < m <= d*t*w for d in ds):
                continue
            short = [d for d in ds if d <= t]
            def central(v):
                return Q(sum(x <= w and v//x <= w for x in divisors(v)), 2)
            z = sum(mobius_power(d, 1)*a[d] for d in short)
            e = sum(mobius_power(d, 2)*a[d]*central(m//d) for d in short)
            small = sum(mobius_power(d, 1) for d in ds if d*w < m)
            self.assertEqual((e-small)*z, central(m)*z*z)
            positive += e*z > 0
        self.assertGreater(positive, 0)


if __name__ == "__main__":
    unittest.main()
