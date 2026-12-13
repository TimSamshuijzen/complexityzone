"""Finite checks for the constant direction and complete triangle sum."""
import csv
from itertools import permutations, product
from pathlib import Path
import unittest

import numpy as np

from constant_direction import decompose, profile, radial
from fixed_triangles import sample
from gap_averages import directions
from kloosterman_boxes import trace
from large_determinants import centered
from scalar_ratios import features, powers
from selected_rectangles import next_prime
from shared_cells import one_cell_matrix


class ConstantDirectionTests(unittest.TestCase):
    def test_dilation(self):
        for K in (4, 5):
            p, B = next_prime(K**4), sample(K)[0] + [(5, 2), (7, 1), (7, -1), (1, 0)]
            u, v, _ = next(directions(p, K))
            f, orbit = trace(p), powers(p)
            Z = radial(p, K, u, v, f, B, orbit)
            for i in (0, 3, 10, p-2):
                direct = centered(p, K, u*orbit[i] % p, v*orbit[i] % p, f, B)
                np.testing.assert_allclose(Z[i], direct, atol=1e-13)

    def test_all_scalar_pairs(self):
        # One representative (1,n) of each nonvertical field direction.
        p, K, u, v = 83, 3, 1, 8
        B = [(1, n) for n in range(p)]
        orbit, f = powers(p), trace(p)
        Z = radial(p, K, u, v, f, B, orbit)
        H = features(p, K, u, v, f, 2*np.arange(p) % p)
        W = np.kron(one_cell_matrix(K), one_cell_matrix(K))
        t = np.arange(p)
        expected = 0.
        for i, rho in enumerate(orbit):
            s = (2*rho) % p
            r = (rho+7*pow(5, -1, p)*t) % p
            q = H[s]*H*((t != s) & (t != 0))[:, None]
            raw = (q @ W) @ q.T
            row = (raw[t, r]-raw.mean(axis=1))*16/K**8
            np.testing.assert_allclose(Z[i], row[(5*rho*t) % p], atol=1e-12)
            expected += row @ row
        self.assertAlmostEqual(np.sum(Z*Z), expected, places=12)

    def test_modal_energies(self):
        rng = np.random.default_rng(42)
        Z = rng.normal(size=(11, 16, 8))
        total, diag, dc, first, left, trivial, peak, right, rdc = decompose(Z)
        U, singular, V = np.linalg.svd(Z[:, 0], full_matrices=False)
        Y = Z.sum(axis=2)
        b = U[:, 0] @ Y
        a = (Z @ V[0])*V[0].sum()
        c = np.exp(-2j*np.pi*np.outer(np.arange(16), np.arange(16))/16) @ b/16
        self.assertAlmostEqual(total, Y[:, 0] @ Y[:, 0]/11)
        self.assertAlmostEqual(diag, np.mean(Y**2))
        self.assertAlmostEqual(dc, np.mean(Y.mean(axis=1)**2))
        self.assertAlmostEqual(first, (singular[0]*V[0].sum())**2/11)
        self.assertAlmostEqual(first, b[0]**2/11)
        self.assertAlmostEqual(left, np.sum(abs(c)**2)/11)
        self.assertAlmostEqual(trivial, abs(c[0])**2/11)
        self.assertAlmostEqual(peak, np.max(abs(c)**2)/11)
        self.assertAlmostEqual(right, np.mean(a**2))
        self.assertAlmostEqual(rdc, np.mean(a.mean(axis=1)**2))
        self.assertAlmostEqual(np.mean((Z @ V.T)**2), np.mean(Z**2))

    def test_shape_support(self):
        # The six private cells of R,Q determine all three rows and columns.
        labels = list(permutations(range(4), 3))
        shapes = []
        for (x, X, U), (y, Y, V) in product(labels, repeat=2):
            R, Q = set(product((x, X), (y, Y))), set(product((x, U), (y, V)))
            private = R ^ Q
            self.assertEqual(len(private), 6)
            self.assertEqual({i for i, j in private}, {x, X, U})
            self.assertEqual({j for i, j in private}, {y, Y, V})
            shapes.append((R, Q))
        for R, Q in shapes[:25]:
            compatible = 0
            for A, B in shapes:
                if (R ^ Q) <= A | B:
                    compatible += 1
                if R == A and Q != B:
                    self.assertTrue((Q ^ B) - R)
            self.assertLessEqual(compatible, 36)

    def test_sparse_characters(self):
        rng = np.random.default_rng(7)
        X = rng.normal(size=(7, 30))+1j*rng.normal(size=(7, 30))
        d = 3
        top = np.argsort(abs(X))[:, -d:]
        choice = np.take_along_axis(X, top, axis=1)
        self.assertLessEqual(np.sum(abs(choice.sum(axis=1))**2), d*np.sum(abs(X)**2))
        cost = sum(np.sum(abs(X*np.roll(X, h, axis=1))) for h in range(d))
        self.assertLessEqual(cost, d*np.sum(abs(X)**2)+1e-10)

    def test_archive(self):
        with Path(__file__).with_name("constant_direction.csv").open() as f:
            rows = list(csv.reader(f))[1:]
        with Path(__file__).with_name("large_determinants.csv").open() as f:
            base = list(csv.DictReader(f))
        self.assertEqual([int(row[0]) for row in rows], list(range(4, 8)))
        for row, old in zip(rows, base):
            K = int(row[0])
            self.assertAlmostEqual(float(row[5]), float(old["constant_total"]), places=13)
            self.assertAlmostEqual(float(row[8]), float(old["leading_constant_term"]), places=13)
            if K <= 5:
                np.testing.assert_allclose(np.array(row, float), np.array(profile(K), float),
                                           atol=1e-14)

    def test_exclusions(self):
        with self.assertRaises(ValueError):
            profile(3)
        with self.assertRaises(ValueError):
            radial(83, 3, 1, 8, trace(83), [(1, 1)], powers(83), S=(2, 0, 7))
        with self.assertRaises(ValueError):
            decompose(np.zeros((4, 3, 2)))


if __name__ == "__main__":
    unittest.main()
