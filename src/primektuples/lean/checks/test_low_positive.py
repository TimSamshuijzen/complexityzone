"""Finite signs, support and cutoff bounds from LOW_POSITIVE.md."""
from math import log
import unittest

from test_quarter_factors import divisors, mobius_power, powers
from test_three_prime_region import original


class LowPositiveTests(unittest.TestCase):
    def test_change_only_on_two_strips(self):
        changed = set()
        for m in range(501, 18000):
            if max(powers(m).values()) > 1:
                continue
            ps = sorted(powers(m))
            ds = divisors(m)
            w = int(m**.62)+1
            central = sum(d <= w and m//d <= w for d in ds)//2
            for b, t in ((1, 2), (2, 3), (3, 5), (5, 6)):
                if t*t*w >= m:
                    continue
                i = original(m, w, t)
                before = i*sum(mobius_power(d, 1) for d in ds if d <= b)
                after = (i if ps[0] > t else
                         central*sum(mobius_power(d, 1) for d in ds if d <= t)**2)
                self.assertGreaterEqual(after, 0)
                if after:
                    self.assertGreaterEqual(len(ps), 3)
                    self.assertLessEqual(ps[-1], w)
                    self.assertGreater(m//(ps[-1]*ps[-2]), t)
                if after != before:
                    short = any(b < d <= t for d in ds)
                    edge = any(d*w < m <= t*d*w for d in ds)
                    self.assertTrue(short or edge)
                    changed.add((short, edge))
        self.assertIn((True, False), changed)
        self.assertIn((False, True), changed)

    def test_log_budget(self):
        gamma = log(50)/100+1/100
        self.assertLess(gamma, .05)
        self.assertLess(2*log(8)/100, .042)
        self.assertLess(3*.05+.042, .2)
        self.assertLess(.391+.041+.01, .49)

    def test_large_prime_need_not_have_smallest_partner(self):
        # q=11 is not smallest, but p exceeds m/W on its own.
        count = 0
        for m in range(11*13, 42000, 11):
            ps = sorted(powers(m))
            if len(ps) < 3 or ps[0] >= 11 or max(powers(m).values()) > 1:
                continue
            p = ps[-1]
            w = int(m**.62)+1
            if p*w < m or p*11 > w:
                continue
            self.assertGreaterEqual(original(m, w, 1), 2)
            count += 1
        self.assertGreater(count, 5)


if __name__ == "__main__":
    unittest.main()
