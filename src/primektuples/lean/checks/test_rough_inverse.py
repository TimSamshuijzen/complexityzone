"""Finite checks for the rough inverse, the crossing rule and the sign margins."""
from itertools import product
from math import gcd, log
import unittest

from central_divisors import least_factors
from rough_inverse import TIERS, complement, sample
from test_mixed import factors
from test_proper_products import retained, squarefree_divisors


def conv(a, b):
    c = [0]*len(a)
    for i, x in enumerate(a):
        if x:
            for j in range(1, (len(a)-1)//i+1):
                c[i*j] += x*b[j]
    return c


def cross(n, f, w, y):
    result = 0
    for h, s in squarefree_divisors(n):
        largest = max(factors(h), default=1)
        if largest > y:
            continue
        if f*h < w:
            result += s
        elif f*(h//largest) < w:
            assert w <= f*h < w*y
            if not any(largest < p <= y for p in factors(n//h)):
                result += s
    return result


class RoughTests(unittest.TestCase):
    def test_inverse(self):
        unit = [0, 1]+[0]*299
        for y in (1, 2, 5, 11):
            r = [0]+[int(min(factors(n), default=y+1) > y) for n in range(1, len(unit))]
            m = [0]+[r[n]*dict(squarefree_divisors(n)).get(n, 0)
                     for n in range(1, len(unit))]
            self.assertEqual(conv(m, r), unit)
            for w in (2, 5, 21, 33):
                b = [v if i <= w else 0 for i, v in enumerate(m)]
                c = [i-j for i, j in zip(unit, conv(b, r))]
                self.assertFalse(any(c[:w+1]))
                self.assertEqual(m, [i+2*j-k for i, j, k in
                                     zip(conv(m, conv(c, c)), b, conv(r, conv(b, b)))])

    def test_first_crossing(self):
        for y, w in product((2, 5, 11), (3, 5, 10, 17)):
            for f in range(1, w):
                for n in range(1, 281):
                    expected = all(p > y for p in factors(n))
                    self.assertEqual(cross(n, f, w, y), expected, (n, f, w, y))

    def test_complement(self):
        spf = least_factors(1500)
        for m in range(2, 1501):
            ds = squarefree_divisors(m)
            mu = dict(ds).get(m, 0)
            for cutoff in (2, 3, 5, 10, 11, 34, 79):
                sign, g = complement(m, cutoff, spf)
                self.assertEqual(sign, mu)
                if mu:
                    a = sum(s*log(m//d) for d, s in ds if d <= cutoff)
                    prime_log = log(m) if not spf[m] else 0.
                    self.assertAlmostEqual(a, prime_log+sign*g)

    def test_quadrants(self):
        x = 20000
        spf = least_factors(2*x+2)
        for y in (2, 5, None):
            depth, cutoff, sums = sample(x, spf, y)
            moments = {(i, j): 0. for i, j in product((0, 1), repeat=2)}
            for n in range(x+1, 2*x+1):
                if not retained(n, depth):
                    continue
                def high(m):
                    return sum(s*log(m//d) for d, s in squarefree_divisors(m) if d > cutoff)
                direct = high(n)*high(n+2)
                if direct:
                    a, b = [(-1)**len(factors(m)) for m in (n, n+2)]
                    for i, j in moments:
                        moments[i, j] += direct*(a**(1-i))*(b**(1-j))
            for (a, b), (_, value, _) in sums.items():
                self.assertAlmostEqual(value, sum(v*a**i*b**j for (i, j), v in
                                                  moments.items())/4, places=7)

    def test_tiers(self):
        self.assertEqual(TIERS[-1], (571, 571))
        previous = 490
        for u, v in TIERS:
            self.assertLess(previous, u)
            self.assertLessEqual(u, v)
            self.assertLess(max(2*u+5*v, 5*u+2*v), 4000)
            previous = u

    def test_row_exponents(self):
        for u, low, high in ((50000, 100, 9900), (51000, 2100, 8500),
                             (52000, 4100, 7100), (52300, 4700, 6200),
                             (52380, 4765, 4775)):
            self.assertLessEqual(low, high)
            self.assertLess(2*u-low, 100000)
            self.assertLess(7*u+5*high, 400000)
            self.assertLess(19*u+high, 1000000)

    def test_center_and_rows(self):
        x = 20000
        spf = least_factors(2*x+2)
        def weights(m):
            ds = squarefree_divisors(m)
            mu = dict(ds)[m]
            prime = 0. if spf[m] else log(m)
            center = sum(s*log((m//d)/d)/2 for d, s in ds if d*d < m)
            self.assertAlmostEqual((1-mu)*center, prime)
            return ds, prime, center
        for direction in (-2, 2):
            rows = {}
            totals = [0.]*5
            for n in range(x+1, 2*x+1):
                if not retained(min(n, n+direction), 3):
                    continue
                ds, p, a = weights(n)
                es, q, b = weights(n+direction)
                for i, t in enumerate((p*q, a*b, p*b, a*q, (2*a-p)*(2*b-q))):
                    totals[i] += t
                for d, sign in ds:
                    if not 19 < d <= 200:
                        continue
                    w = sign*log(n//d)
                    cut = 211 if d <= 105 else 201
                    row = rows.setdefault(d, [0., 0.])
                    short = sum(s*log((n+direction)//e) for e, s in es if e <= cut)
                    row[0] += w*(q-short)
                    for e, s in es:
                        if e > cut:
                            row[1] += w*s*log((n+direction)//e)
            self.assertGreater(len(rows), 20)
            for difference, direct in rows.values():
                self.assertAlmostEqual(difference, direct, places=8)
            pp, aa, pb, aq, ee = totals
            self.assertAlmostEqual(ee-pp, 4*aa-2*pb-2*aq, places=7)

    def test_crt_phase(self):
        for d, e, z, t, h in product(range(2, 14), (3, 5, 9), (4, 5, 7), (0, 1, 4), (-2, 2)):
            if gcd(d, e*z) != 1 or gcd(e, z) != 1:
                continue
            a = (-h*z*pow(d*z, -1, e) + t*e*pow(d*e, -1, z)) % (e*z)
            self.assertEqual((d*a+h) % e, 0)
            self.assertEqual((d*a-t) % z, 0)


if __name__ == "__main__":
    unittest.main()
