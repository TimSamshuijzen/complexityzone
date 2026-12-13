"""Direct checks of sample dilations, row collisions and the overlap bound."""
from collections import Counter
import csv
from math import gcd
from pathlib import Path
import unittest

import numpy as np

from gap_averages import (all_gaps, directions, height_kernel, profile, radial_terms,
                          row_collisions)
from kloosterman_boxes import sample, trace
from selected_rectangles import split


class GapAveragesTest(unittest.TestCase):
    def test_all_gaps_against_direct_sums(self):
        K, p = 3, 83
        n, values = all_gaps(p, K)
        f = trace(p)
        xs = np.arange(K, 2*K)
        for h in range(1, p):
            weights = sample(p, K, h=h)
            self.assertEqual(sum(weights.values()), n)
            sums = np.zeros(3)
            for (u, v), weight in weights.items():
                matrix = f[(u*xs[:, None]+v*xs) % p]
                _, rep, off = split(matrix)
                sums += weight*np.array([off, abs(off), abs(rep-2/K)])
            np.testing.assert_allclose(sums/n, values[:, h-1], atol=2e-14)
        np.testing.assert_allclose(values, values[:, ::-1], atol=2e-14)

    def test_row_collisions(self):
        for p, K in ((83, 3), (257, 4), (631, 5)):
            weights = sample(p, K, h=-2)
            counter = Counter()
            for (u, v), n in weights.items():
                for x in range(K, 2*K):
                    counter[u*x % p, v] += n
            self.assertEqual(row_collisions(p, K),
                             (sum(c*c for c in counter.values()), max(counter.values())))

    def test_four_ratios(self):
        p, K = 257, 4
        seen = {}
        matched = 0
        ds = [d for d in range(K*K+1, 2*K*K+1) if gcd(d, 1080) == 1]
        for d in ds:
            for e in ds:
                if gcd(d, e) != 1:
                    continue
                for j in range(1, K*K+1):
                    if gcd(j, d*e) != 1:
                        continue
                    for x in range(K, 2*K):
                        key = (x*j*pow(d*d*e, -1, p) % p, j*pow(d*e*e, -1, p) % p)
                        if key in seen:
                            a, b, y, k = seen[key]
                            A, B, r, t = [(l*pow(m, -1, p)) % p for l, m in
                                          ((d, a), (e, b), (x, y), (j, k))]
                            self.assertEqual(A, r*B % p)
                            self.assertEqual(t, A*B*B % p)
                            matched += 1
                        seen[key] = (d, e, x, j)
        self.assertGreater(matched, 0)

    def test_kernel_and_gram(self):
        p, K = 83, 3
        J = K*K
        counts, heights = height_kernel(p, J)
        self.assertEqual(sum(counts.values()), J*J)
        # J^2 < p, so all lifts of a given ratio are proportional over Q.
        for r, height in heights.items():
            self.assertEqual(counts[r], J//height)
        # Compare actual sample overlaps to those with the j test removed.
        lines = list(directions(p, K))
        weights = [sample(p, K, h=h) for h in range(1, p)]
        gram = np.array([[sum(c*g[key] for key, c in f.items())
                          for g in weights] for f in weights])
        for h in range(1, p):
            self.assertEqual(gram[0, h-1],
                             sum(sum((j*h) % p in js for j in js)
                                 for _, _, js in lines))
            self.assertLessEqual(gram[0, h-1], len(lines)*counts[h])
        for i in range(1, p):
            for j in range(1, p):
                self.assertEqual(gram[i-1, j-1], gram[0, (j*pow(i, -1, p)) % p-1])

    def test_radial_decomposition(self):
        for p, K in ((83, 3), (257, 4), (631, 5)):
            direct = all_gaps(p, K)[1][0]
            for h in (2, -2, 7):
                terms = radial_terms(p, K, h)
                if K == 5:
                    self.assertIn(7, terms)  # 49 is an allowed denominator.
                else:
                    self.assertEqual(set(terms), {1})
                total = sum(row.sum() for row in terms.values())
                self.assertAlmostEqual(total.real, direct[h % p-1], places=12)
                self.assertAlmostEqual(total.imag, 0., places=12)
                for row in terms.values():
                    np.testing.assert_allclose(row[1:], row[:0:-1].conj(), atol=1e-14)
                # The zero frequency averages each scalar over the whole field.
                self.assertAlmostEqual(sum(row[0].real for row in terms.values()),
                                       direct.mean()*(p-1)/p, places=12)

    def test_archive(self):
        path = Path(__file__).with_name("gap_averages.csv")
        with path.open(newline="") as f:
            saved = list(csv.reader(f))[1:]
        self.assertEqual([int(row[0]) for row in saved], list(range(3, 9)))
        for row in saved:
            np.testing.assert_allclose(np.array(profile(int(row[0])), dtype=float),
                                       np.array(row, dtype=float), atol=1e-10, rtol=1e-10)


if __name__ == "__main__":
    unittest.main()
