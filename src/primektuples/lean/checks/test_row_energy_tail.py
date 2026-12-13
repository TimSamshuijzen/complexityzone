"""Checks for the positive row tails and the repeated private-row moment."""
import csv
from itertools import permutations, product
from pathlib import Path
import unittest

import numpy as np

from row_energy_tail import CASES, FIELDS, THRESHOLDS, accumulate, calculate


class RowEnergyTailTests(unittest.TestCase):
    def test_expanded_rectangles(self):
        # Direct ordered expansion. Include a tied largest entry and a zero row.
        M = np.array([[1., 2., -2., 1.], [2., 1., 1., 1.],
                      [-2., -1., -1., -1.], [0., 0., 0., 0.]])
        K = len(M)
        G = M @ M.T/K
        levels = np.unique(np.r_[THRESHOLDS, (G @ G).diagonal()])
        expected = np.zeros((len(levels), len(FIELDS)))
        actual = np.zeros_like(expected)
        accumulate(M, levels, actual)
        for x in range(K):
            others = [a for a in range(K) if a != x]
            r = {a: sum(M[x, y]*M[a, y]*M[x, z]*M[a, z]
                        for y, z in permutations(range(K), 2))/K**2 for a in others}
            R = sum(r.values())
            repeated = sum(r[a]*r[a]*r[b]*r[c] for a, b, c in product(others, repeat=3))
            self.assertGreaterEqual(repeated, 0)
            d = (G @ G)[x, x]
            values = np.sort(G[x, others]**2)
            v = values.sum()
            F = sum(values**2)
            for i, t in enumerate(levels):
                if d > t:
                    spread = F > 0 and v*v/F >= (K-1)/2
                    expected[i, :7] += [1, d**3, d**4, G[x, x]**6, v**3,
                                         values[:-1].sum()**3, spread*v**3]
                    expected[i, 11:13] += [F, F*d*d]
                if abs(R) > t:
                    expected[i, 7:11] += [R > t, max(R, 0)**3, max(-R, 0)**3, R**4]
                    expected[i, 13] += repeated
        np.testing.assert_allclose(actual, expected, atol=1e-13)

    def test_archive(self):
        with Path(__file__).with_name("row_energy_tail.csv").open(newline="") as src:
            rows = list(csv.DictReader(src))
        self.assertEqual(len(rows), len(CASES)*len(THRESHOLDS))
        with Path(__file__).with_name("private_row_gram.csv").open(newline="") as src:
            gram = {int(r["K"]): r for r in csv.DictReader(src)}
        for K, p in CASES:
            data = [r for r in rows if int(r["K"]) == K]
            self.assertTrue(all(int(r["p"]) == p for r in data))
            np.testing.assert_array_equal([float(r["threshold"]) for r in data], THRESHOLDS)
            A = np.array([[float(r[k]) for k in FIELDS] for r in data])
            self.assertTrue(np.all(A >= 0))
            self.assertTrue(np.all(np.diff(A, axis=0) <= 1e-13))
            self.assertTrue(np.all(A[:, 3]+A[:, 4] <= A[:, 1]+1e-12))
            self.assertTrue(np.all(A[:, 5:7] <= A[:, 4:5]+1e-12))
            self.assertTrue(np.all(A[:, 1]*THRESHOLDS <= A[:, 2]+1e-12))
            self.assertTrue(np.all(A[:, 7]*THRESHOLDS**3 <= A[:, 8]+1e-12))
            self.assertEqual(data[0]["vectors"], gram[K]["vectors"])
            self.assertAlmostEqual(A[0, 1], float(gram[K]["row_cubic"]), places=8)
            self.assertAlmostEqual(K*A[0, 11], float(gram[K]["D"]), places=9)
            if K == 5:
                count, sums = calculate(K, p, workers=1)
                self.assertEqual(count, int(data[0]["vectors"]))
                np.testing.assert_allclose(A, sums, atol=1e-14)


if __name__ == "__main__":
    unittest.main()
