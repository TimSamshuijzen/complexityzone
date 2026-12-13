"""Checks for the fixed-gap triangular correlation."""
from collections import Counter
import csv
from itertools import combinations, product
from math import gcd
from pathlib import Path
import unittest

import numpy as np

from fixed_triangles import arguments, classify, profile, sample, statistic
from gap_averages import directions
from kloosterman_boxes import trace
from selected_rectangles import next_prime


class FixedTrianglesTests(unittest.TestCase):
    def test_dual_fourth_moment(self):
        B = np.random.default_rng(411).normal(size=(7, 11))
        dual = np.einsum("ix,jx,kx,lx->ijkl", B, B, B, B)
        self.assertAlmostEqual((dual**2).sum(), ((B.T @ B)**4).sum(), places=7)

    def test_four_graph_types(self):
        p, u, v = 1000000007, 1, 10007
        T = (2, 1, 5)
        R = (10, 11, 12, 13)
        for i in range(3):
            for j in range(3):
                Q = R[:i]+(16, 17)[i:]+R[2:2+j]+(17, 18)[j:]
                expected = "diagonal" if Q == R else (i+j if i*j else 0)
                self.assertEqual(classify(p, u, v, (1, 2), T, T, R, Q), expected)
        # A nonidentity matrix with the same first scalar matches all cells.
        self.assertEqual(classify(p, u, v, (1, 2), T, (2, 0, 7), R, R), 4)

    def test_independent_and_excluded(self):
        R = (1, 2, 1, 2)
        T = (2, 1, 5)
        self.assertEqual(classify(101, 1, 7, (5, 1), T, T, R, R), "excluded")
        self.assertEqual(classify(101, 1, 7, (5, 3), T, T, R, R), "independent")

    def test_direct_partition(self):
        K = 3
        p = next_prime(K**4)
        f = trace(p)
        B, matrices = sample(K)
        pairs = list(combinations(range(K, 2*K), 2))
        rects = [x+y for x, y in product(pairs, repeat=2)]
        sums = Counter()
        equal = both = 0.
        lines = list(directions(p, K))
        for u, v, _ in lines:
            for m, n in B:
                terms = {}
                for T, R in product(matrices, rects):
                    a, b, c = T
                    s, t = a*m, b*m+c*n
                    if s*t*(s-t) % p:
                        terms[T, R] = np.prod([f[2*z*(u*x+v*y) % p]
                                               for x, y, z in product(R[:2], R[2:], (s, t))])
                for (T, R), (S, Q) in product(terms, repeat=2):
                    w = terms[T, R]*terms[S, Q]*(4/K**4)**2/len(lines)
                    sums[classify(p, u, v, (m, n), T, S, R, Q)] += w
                    if T == S:
                        equal += w
                        if R == Q:
                            both += w
        np.testing.assert_allclose(statistic(K, B, matrices)[:3],
                                   [sum(sums.values()), equal, both], atol=1e-12)

    def test_excluded_pairs_do_not_enter_prediction(self):
        result = statistic(6, [(5, 1)], [(2, 1, 5)])
        np.testing.assert_equal(result, np.zeros(4))
        B = [(m, n) for m in range(1, 20) for n in range(1, 20) if gcd(m, n) == 1]
        _, _, mask = arguments(1297, B, [(2, 1, 5), (3, 0, 7)])
        self.assertEqual(mask.sum(), 2*len(B)-2)

    def test_archive(self):
        with Path(__file__).with_name("fixed_triangles.csv").open() as f:
            rows = list(csv.reader(f))[1:]
        for row in rows:
            K = int(row[0])
            if K <= 8:
                np.testing.assert_allclose(np.array(row, float), np.array(profile(K), float),
                                           atol=1e-11)

    def test_inputs(self):
        for args in [(2, [(1, 1)], [(2, 1, 5)]), (4, [], [(2, 1, 5)]),
                     (3, [(1, 1)], [], 2), (3, [(1, 1)], [(2, 1, 5)], 83)]:
            with self.assertRaises(ValueError):
                statistic(*args)


if __name__ == "__main__":
    unittest.main()
