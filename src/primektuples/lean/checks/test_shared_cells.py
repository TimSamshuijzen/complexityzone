"""Finite expansion, complete partner rows and the incidence estimates."""
import csv
from itertools import combinations, product
from pathlib import Path
import unittest

import numpy as np

from fixed_triangles import sample
from gap_averages import directions
from kloosterman_boxes import trace
from selected_rectangles import next_prime
from shared_cells import line_data, one_cell_matrix, one_cell_sum, pencil, profile, row_stats


def grid(K):
    edges = list(combinations(range(K, 2*K), 2))
    return [set(product(x, y)) for x, y in product(edges, repeat=2)]


class SharedCellsTests(unittest.TestCase):
    def test_inclusion_exclusion(self):
        K = 5
        rects = grid(K)
        V = np.array([[len(R & Q) for Q in rects] for R in rects])
        W = one_cell_matrix(K)
        self.assertTrue(np.array_equal(np.kron(W, W), V == 1))
        E = np.array([[sum((x, y) in R for x, y in line) == 2
                       for line in combinations(product(range(K, 2*K), repeat=2), 2)
                       if line[0][0] == line[1][0] or line[0][1] == line[1][1]]
                      for R in rects], int)
        self.assertTrue(np.array_equal(V-2*E @ E.T+4*np.eye(len(V)), V == 1))
        x = np.arange(len(V), dtype=float)[None, :]
        np.testing.assert_array_equal(one_cell_sum(x, W), x @ (V == 1))

    def test_direct_expansion(self):
        T, S = (2, 0, 5), (2, 1, 7)
        for K in (3, 4):
            p, B = next_prime(K**4), sample(K)[0]
            u, v, _ = next(directions(p, K))
            f, R = trace(p), grid(K)
            expected = np.zeros(3)
            for m, n in B:
                s, t, r = 2*m, 5*n, m+7*n
                if s in (t, r):
                    continue
                def term(Q, h):
                    return np.prod([f[2*j*(u*x+v*y) % p] for x, y in Q for j in (s, h)])
                X, Y = [term(Q, t) for Q in R], [term(Q, r) for Q in R]
                for i, j in product(range(len(R)), repeat=2):
                    q = len(R[i] & R[j])
                    expected += X[i]*Y[j]*np.array([1, q, q == 1])*16/K**8
            observed, _ = line_data(p, K, u, v, f, B, T, S, False)
            np.testing.assert_allclose(observed, expected, atol=1e-12)

    def test_full_field_and_packets(self):
        for p, B in [(11, [(1, 1), (2, 2), (3, -1), (1, 0)]),
                     (17, [(1, 5), (4, 3), (2, 1), (3, 2)])]:
            table = np.random.default_rng(p).normal(size=(len(B), p))
            direct = [sum(z[(b*m+c*n) % p] for z, (m, n) in zip(table, B))
                      for b, c in product(range(p), repeat=2)]
            np.testing.assert_allclose(row_stats(B, table), [np.mean(direct), np.var(direct)])

    def test_all_partner_rows(self):
        K = 3
        p = next_prime(K**4)
        B = [(1, 1), (2, 1), (1, 2), (1, 3)]
        T, S = (2, 0, 5), (2, 1, 7)
        f = trace(p)
        u, v, _ = next(directions(p, K))
        _, table = line_data(p, K, u, v, f, B, T, S, True)
        direct = [sum(table[i, (b*m+c*n) % p] for i, (m, n) in enumerate(B))
                  for b, c in product(range(p), repeat=2)]
        np.testing.assert_allclose(row_stats(B, table), [np.mean(direct), np.var(direct)])
        for b, c in ((0, 0), (2, 0), (0, 5), (1, 7), (5, 1)):
            values, _ = line_data(p, K, u, v, f, B, T, (2, b, c), False)
            self.assertAlmostEqual(values[2], direct[p*b+c])

    def test_pencil(self):
        p, b, c = 17, 7, 2
        B = [(1, 1), (2, 2), (3, -1), (1, 0), (3, 5)]
        table = np.random.default_rng(42).normal(size=(len(B), p))
        values = np.array([[sum(z[(i*m+j*n) % p] for z, (m, n) in zip(table, B))
                            for j in range(p)] for i in range(p)])
        centered = values - values.mean()
        direct = [np.mean([centered[(b-d*x) % p, (c+x) % p] for x in range(p)])
                  for d in range(p)]
        delta = pencil(B, table, b, c)
        np.testing.assert_allclose(delta, direct, atol=1e-12)
        self.assertAlmostEqual(centered[:, c].mean(), 0.)
        self.assertAlmostEqual(delta.sum(), centered[b, c])
        off = sum(delta[i]*delta[j] for i in range(p) for j in range(p) if i != j)
        self.assertAlmostEqual(off + delta @ delta, centered[b, c]**2)

    def test_determinant_groups(self):
        # Both unequal lengths and determinants near nonzero multiples of p.
        from math import gcd
        p = 83
        B = [(m, n) for m in range(1, 17) for n in range(-16, 17)
             if gcd(m, n) == 1]
        m, n = np.asarray(B).T
        det = np.outer(m, n) - np.outer(n, m)
        table = np.random.default_rng(p).normal(size=(len(B), p))
        b, c = 1, 7
        lines = pencil(B, table, b, c)
        z = table[np.arange(len(B)), (b*m+c*n) % p] - table.mean(axis=1)
        off = np.outer(z, z)[det % p != 0].sum()
        self.assertAlmostEqual(off, lines.sum()**2 - lines @ lines)
        lengths = np.hypot(m, n)
        near = np.minimum(det % p, -det % p)
        self.assertTrue(np.any((near == 1) & (abs(det) > p)))
        for r, R in product([1, 2, 4, 8, 16], repeat=2):
            ix = (r <= lengths) & (lengths < 2*r)
            iy = (R <= lengths) & (lengths < 2*R)
            block = det[np.ix_(ix, iy)]
            for H in (1, 3, 10):
                deg = ((abs(block) > 0) & (abs(block) <= H)).sum(axis=1)
                # The arc has length at most pi H/(rR), spacing at least 1/(4R^2).
                self.assertTrue(np.all(deg <= 1 + 4*np.pi*H*R/r))
            for row in block:
                _, counts = np.unique(row, return_counts=True)
                self.assertLessEqual(counts.max(), 1+4*R/r)

    def test_short_covariance_duality(self):
        K = 4
        rects = grid(K)
        H = np.random.default_rng(42).normal(size=(12, len(rects)))
        G = H.T @ H/len(H)
        left = right = 0.
        for cell in product(range(K, 2*K), repeat=2):
            ix = [i for i, R in enumerate(rects) if cell in R]
            left += np.sum(G[np.ix_(ix, ix)]**2)
            right += np.mean((H[:, ix] @ H[:, ix].T)**2)
        self.assertAlmostEqual(left, right)

    def test_lifts(self):
        for A, primes in [(2, [2, 3, 5, 7]), (4, [5, 7, 11, 13])]:
            lo = [a for a in primes if A <= a < 2*A]
            hi = [c for c in primes if 2*A <= c < 4*A]
            counts = {}
            for a, c in product(lo, hi):
                for b, m, n in product(range(c), range(1, 18), range(-4, 6)):
                    j, k = a*m, b*m+c*n
                    if k and j != k:
                        counts[j, k] = counts.get((j, k), 0)+1
            for (j, k), v in counts.items():
                bound = sum(j % a == 0 for a in lo)*(len(hi)+sum(c for c in hi if k % c == 0))
                self.assertLessEqual(v, bound)

    def test_archive(self):
        with Path(__file__).with_name("shared_cells.csv").open() as f:
            rows = list(csv.reader(f))[1:]
        for row in rows:
            K = int(row[0])
            self.assertEqual(bool(row[-1]), K <= 7)
            if K <= 6:
                np.testing.assert_allclose(np.array(row, float),
                                           np.array(profile(K, True), float), atol=1e-11)

    def test_inputs(self):
        with self.assertRaises(ValueError):
            profile(2, True)
        with self.assertRaises(ValueError):
            profile(3, True, S=(3, 1, 7))
        with self.assertRaises(ValueError):
            row_stats([(0, 2)], np.zeros((1, 7)))


if __name__ == "__main__":
    unittest.main()
