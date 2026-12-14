"""Exact cofactor and overlap checks for ORDERED_CORRECTION.md."""
from functools import lru_cache
from itertools import product
import unittest

import numpy as np

from ordered_correction import compatible, data
from test_quarter_factors import divisors, mobius_power, powers
from test_three_prime_region import original


@lru_cache(maxsize=None)
def short(r, d):
    return sum(mobius_power(i, 1) for i in divisors(r) if i <= d)


@lru_cache(maxsize=None)
def inverse(r, d):
    if r == 1:
        return 1
    return -sum(inverse(r//i, d)*short(i, d) for i in divisors(r) if i > 1)


def sharp(n, q, b, w, cutoff):
    # The toy marked pairs use primes >=3 paired with q.
    middle = sum(mobius_power(s, 2) for s in divisors(b) if s > cutoff
                 for i in divisors(b//s) if q*i <= w and n <= w*q*s*i)
    marked = sum(short(b//p, 2) for p in powers(b) if p >= 3 and n <= w*q*p)
    return -middle-2*marked


class OrderedTests(unittest.TestCase):
    def test_inverse(self):
        for d in (1, 2, 5, 11):
            for r in range(1, 401):
                self.assertEqual(sum(inverse(i, d)*short(r//i, d) for i in divisors(r)),
                                 int(r == 1))
                if 1 < r <= d:
                    self.assertEqual(inverse(r, d), 0)

    def test_ordered_correction(self):
        hits = set()
        for (q, r), cutoff, d in product(((7, 43), (43, 61), (71, 101), (131, 197)),
                                           (2, 4), (2, 3, 5)):
            for t in range(2, q):
                if max(powers(t).values()) > 1:
                    continue
                n = q*r*t
                for w in (r, 3*r, 5*r, 10*r, 15*r, 30*r):
                    if not n < w*w or w >= q*r:
                        continue
                    target = original(n, w, cutoff)-2*sum(
                        short(n//(q*p), 2) for p in powers(t)
                        if p >= 3 and n <= w*q*p)
                    self.assertEqual(sharp(n, q, t, w, cutoff), target)
                    terms = []
                    for j in divisors(t):
                        v = sum(inverse(j//b, d)*sharp(n, q, b, w, cutoff)
                                for b in divisors(j))
                        if n > w*q*j:
                            self.assertEqual(v, 0)
                        terms.append(v*short(n//(q*j), d))
                    self.assertEqual(sum(terms), target)
                    if sum(v != 0 for v in terms) > 1:
                        hits.add("overlap")
                    if target and len(powers(t)) > 1:
                        hits.add("composite")
                    if n == w*q*t:
                        hits.add("edge")
        self.assertEqual(hits, {"overlap", "composite", "edge"})

    def test_geometric_witness(self):
        points, weights, lo, hi, active = data(1000)
        x, y, z = points
        self.assertTrue(np.all(x[active] < 570))
        self.assertTrue(np.all(z[active] > 804))
        indices = np.flatnonzero(active)[::1500]
        ends = np.array([[-1, -1], [1, 2000], [3000, 4000], [700, 500]])
        l = np.r_[lo[indices], ends[:, 0]]
        h = np.r_[hi[indices], ends[:, 1]]
        counts = compatible(points, weights, l, h)
        for i, j, mass in zip(l, h, counts):
            test = np.logical_or.reduce([(i <= p) & (p <= j) for p in points])
            self.assertAlmostEqual(mass, weights[test].sum(), places=11)


if __name__ == "__main__":
    unittest.main()
