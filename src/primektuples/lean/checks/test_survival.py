"""Cross-check every intermediate stage against direct coprimality."""
import math
import unittest

import numpy as np

from survival import histories, primes_through, profile


class SurvivalTests(unittest.TestCase):
    def test_all_stages(self):
        primes = primes_through(47)
        # Force many block boundaries, including a window larger than the block.
        for j, counts in histories(primes, block_size=150):
            window = range(primes[j] ** 2, primes[j+1] ** 2)
            modulus = 1
            for i, prime in enumerate([1] + primes[:j+1]):
                modulus *= prime
                singles = [b for b in window if math.gcd(b, modulus) == 1]
                twins = [b for b in singles if math.gcd(b - 2, modulus) == 1]
                composite = {b for b in range(window.start - 2, window.stop)
                             if any(b % q == 0 for q in range(2, math.isqrt(b) + 1))}
                neither = sum(b in composite and b - 2 in composite for b in twins)
                self.assertEqual(list(counts[:, i]), [len(singles), len(twins), neither])

    def test_thresholds(self):
        primes = primes_through(101)
        labels, counts, means = profile(primes)
        initial = labels.index(('power_pct', 0))
        mid = labels.index(('power_pct', 50))
        self.assertTrue(np.all(counts[:2, initial] == 101**2 - 25))
        self.assertTrue(np.all(means[:, initial] == counts[:2, initial]))
        self.assertEqual(counts[2, -1], 0)
        self.assertEqual(counts[1, -1], 206)
        self.assertEqual(counts[1, labels.index(('divisor', 2))], 374)
        self.assertTrue(np.all(np.diff(counts[:, initial:], axis=1) <= 0))
        expected = sum(curve[1, sum(q <= math.isqrt(primes[j]) for q in primes)]
                       for j, curve in histories(primes))
        self.assertEqual(counts[1, mid], expected)
        self.assertAlmostEqual(means[1, -1], 248.15407666943557)


if __name__ == '__main__':
    unittest.main()
