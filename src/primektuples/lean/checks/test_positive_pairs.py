"""Signs of the integer weight at the wider cutoff in POSITIVE_PAIRS.md."""

from fractions import Fraction as Q
from itertools import combinations
from math import log, prod
import unittest

from test_quarter_factors import divisors, mobius_power, powers
from test_three_prime_region import original
from three_prime_region import area


def lower_constant():
    a = area(.335, .336, [(.331, 0)], [(.332, 0)])[1]
    h = log(.334/.333)*log(.048/.0475)
    return 2*a*h*.03/.231


class PositiveTests(unittest.TestCase):
    def test_exact_signs(self):
        cases = set()
        for m in range(501, 18000):
            if max(powers(m).values()) > 1 or len(powers(m)) < 2:
                continue
            ps = sorted(powers(m))
            for w in {int(m**.62)+1, int(m**.60)+1}:
                self.assertGreaterEqual(w**5, m**3)
                for t in (1, 2, 3, 5):
                    if t*t*w >= m:
                        continue
                    weight = original(m, w, t)
                    if ps[0] > t:
                        self.assertGreaterEqual(weight, 0)
                        cases.add(("none", weight > 0))
                    elif ps[1] > t:
                        r = m//ps[0]
                        strip = sum(r <= d*w < m and mobius_power(d, 1) == 1
                                    for d in divisors(r))
                        self.assertEqual(weight, -2*strip)
                        cases.add(("one", weight < 0))
        self.assertEqual(len(cases), 4)

    def test_four_divisors_and_endpoints(self):
        sizes = set()
        for ps in combinations((3, 5, 7, 11, 13, 17, 19, 23), 5):
            for k in range(3, 6):
                q, *others = ps[:k]
                for p in others:
                    m = prod(ps[:k])
                    r = m//(p*q)
                    for w in (max(r, p*q), max(r, p*q)+1, max(r, p*q)+13):
                        if w*w <= m or w >= m:
                            continue
                        count = sum(w*d*(1 if mobius_power(d, 1) == 1 else q) >= m
                                    for d in divisors(r))
                        self.assertEqual(original(m, w, 1), 2*count)
                        self.assertGreaterEqual(count, 1)
                        sizes.add(k)
        self.assertEqual(sizes, {3, 4, 5})

    def test_strip_localization(self):
        found = set()
        for m in range(1000, 25000):
            if max(powers(m).values()) > 1 or len(powers(m)) < 2:
                continue
            w = int(m**.62)+1
            ds = divisors(m)
            for t, b in ((2, 1), (3, 2), (5, 3), (6, 5), (10, 7)):
                if t*t*w >= m or min(powers(m)) > t:
                    continue
                def height(bound):
                    return sum(mobius_power(d, 1) for d in ds if d <= bound)
                i = original(m, w, t)
                strip = any(d*w < m <= d*t*w for d in ds)
                jump = any(b < d <= t for d in ds)
                if not strip:
                    twice = sum(m <= d*w and d <= w for d in ds)
                    self.assertEqual(2*i, twice*height(t))
                    found.add("identity")
                if i*height(b) < 0:
                    self.assertTrue(jump or strip)
                    found.add("negative")
        self.assertEqual(found, {"identity", "negative"})

    def test_sieve_range(self):
        n = Q(3361, 10000)
        d = Q(2311, 10000)
        q = Q(481, 10000)
        eps = Q(1, 100000)
        self.assertLess(2*n+d+2*q, 1-15*eps)
        self.assertLess(2*n+5*d+2*q, 2-40*eps)
        self.assertGreater(4-Q(620, 230), Q(13, 10))
        self.assertGreater(log(3)-log(4)/1.30, .03)
        self.assertAlmostEqual(lower_constant()*1e10, 2.2020375243, places=9)


if __name__ == "__main__":
    unittest.main()
