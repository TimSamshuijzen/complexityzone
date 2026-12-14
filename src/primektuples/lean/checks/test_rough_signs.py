"""Independent finite and numerical checks for ROUGH_SIGNS.md."""

from cmath import exp
from fractions import Fraction as Q
from math import prod
import unittest

from test_quarter_factors import divisors, mobius_power, powers
from test_three_prime_region import original


def sharp(u, cutoff, order=1):
    return sum(mobius_power(d, order) for d in divisors(u) if d <= cutoff)


def correlations(steps=3000, stop=16):
    # Right derivative at 1, trapezoid rule within each unit interval.
    f = [1.] * (steps+1)
    for i in range(steps, steps*stop):
        f.append(f[-1] - f[i-steps]/i - f[i+1-steps]/(i+1))

    def integral(values):
        return (sum(values) - (values[0]+values[-1])/2)/steps

    r = [integral([x*y for x, y in zip(f, f[j*steps:])]) for j in range(3)]
    edge = integral([i*x*x/(i+steps) for i, x in enumerate(f)])
    return r, edge


class RoughSignTests(unittest.TestCase):
    def test_delay_signs(self):
        (r0, r1, r2), edge = correlations()
        self.assertAlmostEqual(r0, 4*r1, places=5)
        self.assertAlmostEqual(r1, 2*r2+2*edge, places=5)
        self.assertGreater(r1, .25)
        self.assertLess(r2, -1/24)

    def test_exact_diagonal(self):
        # The extra factor from summing all admissible supersets is essential.
        for ps in ((2, 3, 5, 7), (5, 7, 11, 13, 17), (2, 3, 5, 7, 11, 13)):
            u = prod(ps)
            ds = divisors(u)
            h = {d: Q(len(divisors(d)), d) for d in ds}
            g = {d: prod((Q(2, p+2) for p in powers(d)), start=Q(1)) for d in ds}
            for b, t in ((1, 1), (6, 12), (13, 20), (35, 35), (45, 99)):
                direct = sum(h[d]*sharp(d, b)*sharp(d, t) for d in ds)

                def inner(q, limit):
                    return sum(g[d]*mobius_power(d, 1)
                               for d in ds if d % q == 0 and d <= limit)

                diagonal = sum(inner(q, b)*inner(q, t)/h[q] for q in ds if q <= b)
                self.assertEqual(direct, sum(h.values())*diagonal)

    def test_loss_of_assignments(self):
        cases = set()
        for m in range(105, 15000):
            if max(powers(m).values()) > 1:
                continue
            w, t, b = int(m**.62)+1, 15, 7
            u = prod(p for p in powers(m) if p <= t)
            r = m//u
            st, sb = sharp(u, t), sharp(u, b)
            f = {x: sharp(u//x, t, 2) for x in divisors(u)}
            self.assertEqual(sum(f.values()), len(f)*st)
            loss = sum(st-f[x] for a in divisors(r) if a*u > w >= a
                       for x in f if x*a > w)
            c = sum(x <= w and m//x <= w for x in divisors(m))//2
            d = sum(mobius_power(d, 1) for d in divisors(m) if d*w < m)
            i = original(m, w, t)
            self.assertEqual(i, int(len(powers(m)) == 1)-d+c*st+loss)
            if loss and sb:
                cases.add(loss > 0)
            if st*sb < 0:
                self.assertTrue(any(b < j <= t for j in divisors(u)))
        self.assertEqual(cases, {False, True})

    def test_edge_fourier_polynomial(self):
        for u in (1, 7, 35, 105, 210, 1155):
            for a, b in ((.07, .19), (-.13, .52), (.1, .1)):
                x = lambda d: exp(1j*a*sum(p*p for p in powers(d)))
                y = lambda d: exp(1j*b*sum(p*p for p in powers(d)))
                direct = sum(x(d)*y(s)*mobius_power(s, 2)
                             for d in divisors(u) for s in divisors(u//d))
                split = prod((1+x(p))/2-y(p) for p in powers(u))
                self.assertAlmostEqual(direct/len(divisors(u)), split, places=11)


if __name__ == "__main__":
    unittest.main()
