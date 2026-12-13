"""Independent finite checks for the arithmetic of quartic translates."""
import csv
from itertools import combinations, product
from pathlib import Path
import unittest

import numpy as np

from kloosterman_boxes import trace
from level_translates import field_tables
from quartic_fibres import counts
from quartic_monodromy import (EXAMPLES, covariance, determinants, exterior_traces,
                                profile, signed_levels)


class QuarticMonodromyTest(unittest.TestCase):
    def test_collisions_over_quadratic_closure(self):
        doubles = 0
        for p in (5, 7, 11, 13, 17, 19, 23, 29, 31):
            tables = field_tables(p)
            for a, b, c in combinations(range(1, p), 3):
                # Permute the choice of diagonal for the first three corners.
                for x, y, z in ((a, b, c), (a, c, b), (b, c, a)):
                    d = (x+y-z) % p
                    if d <= c:
                        continue
                    corners = (x, y, z, d)
                    levels = signed_levels(p, corners, tables)
                    self.assertNotIn((0, 0), levels)
                    self.assertGreaterEqual(sum(n == 1 for n in levels.values()), 2)
                    for (r, s), n in levels.items():
                        self.assertLessEqual(n, 2)
                        if n == 2:
                            doubles += 1
                            self.assertEqual(s, 0)
                            self.assertIn(r, corners)
        self.assertGreater(doubles, 0)

    def test_twisted_product(self):
        for p, c in ((7, (1, 4, 2, 3)), (13, (1, 12, 4, 9)), (29, (1, 12, 4, 9))):
            C, P = counts(p, c)
            alpha = p-5-C
            f = trace(p)
            t = np.arange(1, p)
            H = f[np.outer(c, t) % p].prod(axis=0)
            tau = (P[1:]-(p*p-4*p+11))/p
            roots = np.exp(2j*np.pi*np.arange(p)/p)
            for u in range(1, p):
                left = tau @ roots[u*t % p]
                right = H @ roots[-pow(u, -1, p)*t % p]+1/p**2-(alpha-3)/p
                self.assertAlmostEqual(abs(left-right), 0., places=10)

    def test_exterior_cube_at_regular_levels(self):
        negative = positive = nonzero = 0
        for p in (5, 7, 11, 13, 17, 19, 23):
            for c in [(1, 4, 2, 3)]+([(1, 12, 4, 9)] if p > 12 else []):
                signs = determinants(p, c)
                values = exterior_traces(p, c)
                for r in range(1, p):
                    if signs[r] == -1:
                        negative += 1
                        self.assertEqual(values[r], 0, (p, c, r))
                    if signs[r] == 1:
                        positive += 1
                        nonzero += int(values[r] != 0)
        self.assertEqual((negative, positive, nonzero), (64, 69, 69))

    def test_block_matrix(self):
        x, y = trace(17), trace(17)[2*np.arange(17) % 17]
        for h in (1, 2, 5, 17):
            matrix = np.eye(h)/h-np.ones((h, h))/h**2
            indices = (np.arange(17)[:, None]+np.arange(h)) % 17
            direct = ((x[indices] @ matrix)*y[indices]).sum(axis=1)
            np.testing.assert_allclose(direct, covariance(x, y, h), atol=1e-12)
            self.assertAlmostEqual(np.sum(matrix**2), (h-1)/h**2)
            self.assertLessEqual(np.abs(matrix).sum(), 2.)

    def test_completion_by_relative_positions(self):
        p, step, start = 23, 7, 5
        x = trace(p)
        y = x[2*np.arange(p) % p]
        for h in (1, 2, 4, 6):
            starts = start+step*h*np.arange(p//h)
            positions = (starts[:, None]+step*np.arange(h)) % p
            xx, yy = x[positions], y[positions]
            direct = (xx*yy).mean(axis=1)-xx.mean(axis=1)*yy.mean(axis=1)

            def complete(*factors):
                total = 0.
                for tail in product(range(1-h, h), repeat=len(factors)-1):
                    offsets = (0,)+tail
                    indices = np.arange(-min(offsets), h-max(offsets))
                    levels = (starts[:, None]+step*indices) % p
                    mask = np.zeros(p)
                    mask[levels] = 1.
                    self.assertEqual(mask.sum(), levels.size)
                    row = np.prod([np.roll(z, -step*v) for z, v in zip(factors, offsets)], axis=0)
                    total += np.vdot(np.fft.fft(mask), np.fft.fft(row)).real/p
                return total/(len(starts)*h**len(factors))

            first = complete(x*y)-complete(x, y)
            second = complete(x*y, x*y)-2*complete(x*y, x, y)+complete(x, y, x, y)
            self.assertAlmostEqual(first, direct.mean(), places=12)
            self.assertAlmostEqual(second, np.mean(direct**2), places=12)

    def test_archived_moments(self):
        with Path(__file__).with_name("quartic_monodromy.csv").open() as stream:
            rows = list(csv.reader(stream))[1:]
        self.assertEqual(len(rows), len(EXAMPLES))
        for args, row in zip(EXAMPLES, rows):
            np.testing.assert_allclose(profile(*args), list(map(float, row)), atol=2e-8, rtol=0)


if __name__ == "__main__":
    unittest.main()
