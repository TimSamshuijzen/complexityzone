"""Cross-check both orientations, exact cutoffs and the rectangle sieve."""
import math
import unittest

import numpy as np

from quadratic import cells, joint_profiles, PCT
from survival import primes_through, profile


class JointTests(unittest.TestCase):
    def test_trial_division(self):
        primes = primes_through(101)
        expected = np.zeros((len(PCT), len(PCT)), dtype=int)
        endpoints = {11, 37, 101}
        results = {p: hist for p, _, hist in joint_profiles(primes, endpoints, block_size=93)}
        self.assertEqual(set(results), endpoints)
        for p, q in zip(primes[2:], primes[3:]):
            def index(n):
                f = next((d for d in range(2, math.isqrt(n)+1) if n % d == 0), None)
                if f is None:
                    return len(PCT)-1
                return sum(f**100 > p**k for k in PCT)-1
            for b in range(p*p, q*q):
                i, j = index(b-2), index(b)
                if min(i, j) >= 0:
                    expected[i, j] += 1
            if q in endpoints:
                np.testing.assert_array_equal(results[q], expected)

    def test_diagonal(self):
        primes = primes_through(1009)
        labels, counts, means = profile(primes)
        _, e, hist = next(joint_profiles(primes, {1009}))
        self.assertAlmostEqual(e, means[1, -1])
        for i, k in enumerate(PCT):
            column = labels.index(('power_pct', k))
            pp, cp, pc, cc = cells(hist, i, i)
            self.assertEqual(pp, counts[1, -1])
            self.assertEqual(cc, counts[2, column])
            self.assertEqual(pp + cp + pc + cc, counts[1, column])

    def test_local_densities(self):
        for r in [1, 2, 3, 5, 6, 7, 10, 15, 30, 42, 105, 210]:
            # Simultaneous divisibility, including the exceptional factor at 2.
            actual = sum(x*y*(x*y+2) % r == 0 for x in range(r) for y in range(r))
            expected = math.prod(3 if p == 2 else 3*p-2
                                 for p in primes_through(r) if r % p == 0)
            self.assertEqual(actual, expected)


if __name__ == '__main__':
    unittest.main()
