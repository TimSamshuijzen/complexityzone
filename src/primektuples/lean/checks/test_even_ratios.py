"""Independent finite tests for the even-ratio calculation."""
import csv
from collections import Counter
from itertools import permutations, product
from math import gcd
from pathlib import Path
import unittest

import numpy as np

from constant_direction import radial
from even_ratios import generator_stats, modal_energy, profile, triangular_bounds
from fixed_triangles import sample
from gap_averages import directions
from kloosterman_boxes import trace
from scalar_ratios import powers


class EvenRatioTests(unittest.TestCase):
    def test_autocorrelation(self):
        # Reconstruct the inner products before folding by parity, via an SVD.
        p, K = 257, 4
        orbit, B, f = powers(p), sample(K)[0], trace(p)
        Z = np.stack([radial(p, K, u, v, f, B, orbit) for u, v, _ in directions(p, K)])
        F = modal_energy(Z)
        _, _, V = np.linalg.svd(Z[:, 0], full_matrices=False)
        R = np.fft.fft(Z @ V.T, axis=1)*V.sum(axis=1)/(p-1)
        full = np.stack([np.einsum("ijk,ijk->k", R.conj(), np.roll(R, -h, axis=1))/len(Z)
                         for h in range(p-1)])
        np.testing.assert_allclose(full[1::2], 0, atol=1e-16)
        np.testing.assert_allclose(full[::2, ::-1], np.fft.fft(F, axis=0)/len(F), atol=1e-15)
        np.testing.assert_allclose(full.sum(axis=0), F[0, ::-1], atol=1e-15)

    def test_every_interval(self):
        rng = np.random.default_rng(42)
        for n in (2, 5, 6, 12, 15, 16, 30):
            F = rng.random((n, 4))
            f = F.sum(axis=1)
            rows = generator_stats(f)
            units = [a for a in range(1, n) if gcd(n, a) == 1]
            self.assertEqual(len(rows), len(units))
            # Index the original dual by the inverse unit. Enumerate all starts and lengths.
            H = np.fft.fft(F, axis=0)/n
            for a, (cost, peak, half) in zip(units, rows):
                centered = H[np.arange(n)*pow(a, -1, n) % n] - F[0]/n
                windows = np.array([np.cumsum(np.roll(centered, -s, axis=0), axis=0)
                                    for s in range(n)])
                self.assertLessEqual(abs(windows).max(axis=(0, 1)).sum(), cost+1e-12)
                self.assertAlmostEqual(abs(windows[0].sum(axis=1)).max(), peak)
                self.assertAlmostEqual(abs(windows[:, n//2-1].sum(axis=1)).max(), half)
            self.assertLessEqual(rows[:, 0].mean(), 2*(1+2*np.log(n))*f[1:].sum()/n)

    def test_generator_cost(self):
        # Every order occurs, including orders supported only at nonunit indices.
        for n in (12, 35, 83, 128, 315, 648, 1205):
            f = (np.arange(n) % 17)**2
            expected = 0.
            for j in range(1, n):
                m = n//gcd(j, n)
                reduced = [min(u, m-u) for u in range(1, m) if gcd(u, m) == 1]
                expected += f[j]*m*sum(1/u for u in reduced)/(2*n*len(reduced))
            self.assertAlmostEqual(generator_stats(f)[:, 0].mean(), expected, places=10)

    def test_triangular_bounds(self):
        rng = np.random.default_rng(1080)
        for n in (2, 9, 12, 31):
            F = rng.random((n, 4))
            for length in (1, (n+1)//2, n):
                bounds = triangular_bounds(F, length)
                for a, bound in zip((u for u in range(n) if gcd(u, n) == 1), bounds):
                    phases = np.exp(2j*np.pi*a*np.outer(np.arange(n), np.arange(length))/n)
                    direct = abs(phases.mean(axis=1))**2 @ F
                    np.testing.assert_allclose(bound, direct, atol=1e-12)
                if length == n:
                    np.testing.assert_allclose(bounds, np.broadcast_to(F[0], bounds.shape))
                self.assertGreaterEqual(bounds.min(axis=0).sum()+1e-12, F[0].sum())
                self.assertLessEqual(bounds.min(axis=0).sum(), bounds.sum(axis=1).min()+1e-12)
        with self.assertRaises(ValueError):
            triangular_bounds(F, 0)

    def test_constant_vector_window(self):
        # Equation (16) uses one vector, without any modal decomposition.
        p, K = 257, 4
        orbit, B, f = powers(p), sample(K)[0], trace(p)
        z = np.stack([radial(p, K, u, v, f, B, orbit).sum(axis=1)
                      for u, v, _ in directions(p, K)])
        A = np.fft.fft(z, axis=1)/(p-1)
        n = (p-1)//2
        F = np.mean(z**2, axis=0)
        np.testing.assert_allclose(F[:n], F[n:], atol=1e-14)
        length = n//K
        bounds = triangular_bounds(F[:n, None], length)[:, 0]
        for a, bound in zip((u for u in range(n) if gcd(u, n) == 1), bounds):
            # Powers of the even generator shift the full dual index by 2*a.
            window = sum(np.roll(A, -2*a*j, axis=1) for j in range(length))
            direct = n*np.sum(abs(window)**2)/(len(z)*length**2)
            self.assertAlmostEqual(bound, direct, places=14)
            self.assertGreaterEqual(bound, F[0]-1e-14)

    def test_point_mass(self):
        for n in (13, 30, 48):
            f = np.zeros(n)
            f[0] = 1.
            np.testing.assert_allclose(generator_stats(f), 0, atol=1e-14)
            self.assertAlmostEqual(np.fft.fft(f)[1:].real.sum()/n, 1-1/n)

    def test_slice_singletons(self):
        # All distinct triples, including a zero. Also allow r = t.
        p = 5
        for alpha, beta in ((1, 1), (2, 4)):
            edges = [(l, (s, t), (s, (alpha*s+beta*t) % p))
                     for l, s, t in product(range(1, p), repeat=3)
                     if s != t and (alpha*s+beta*t) % p not in (0, s)]
            for y in permutations(range(p), 3):
                rows = {}
                for e in edges:
                    l, P, Q = e
                    A = Counter((a, l*y[i] % p) for a in P for i in (0, 1))
                    B = Counter((a, l*y[i] % p) for a in Q for i in (0, 2))
                    rows[e] = (A, B, A+B)
                for e, h in product(edges, repeat=2):
                    l, P, Q = e
                    k, U, V = h
                    cross = any((l*y[i]-k*y[j]) % p == 0 for i, j in permutations(range(3), 2))
                    singleton = [1 in (a+b).values() for a, b in zip(rows[e], rows[h])]
                    if set(P) != set(U) and set(Q) != set(V):
                        self.assertTrue(all(singleton[:2]))
                        if not cross:
                            self.assertTrue(singleton[2])
                    elif l != k and not cross:
                        self.assertTrue(singleton[0])

    def test_archives(self):
        with Path(__file__).with_name("even_ratios.csv").open() as stream:
            rows = list(csv.DictReader(stream))
        with Path(__file__).with_name("constant_direction.csv").open() as stream:
            prev = list(csv.DictReader(stream))
        self.assertEqual([int(row["K"]) for row in rows], list(range(4, 8)))
        for row, old in zip(rows, prev):
            K = int(row["K"])
            self.assertEqual(2*int(row["even"]), int(old["p"])-1)
            self.assertAlmostEqual(float(row["fixed_total"]), float(row["signed_nontrivial"])
                                   + float(row["right_diagonal"]), places=14)
            for new, key in (("fixed_total", "fixed_total"), ("leading_fixed", "leading_fixed"),
                             ("leading_diagonal", "right_diagonal")):
                self.assertAlmostEqual(float(row[new]), float(old[key]), places=14)
            self.assertLessEqual(float(row["fixed_total"]), float(row["modal_upper"]))
            self.assertLessEqual(float(row["modal_upper"]), float(row["best_upper"]))
            self.assertLessEqual(float(row["best_upper"]), float(row["mean_upper"]))
            if K <= 5:
                np.testing.assert_allclose(np.array(list(row.values()), float),
                                           np.array(profile(K), float), atol=1e-14)

    def test_exclusions(self):
        with self.assertRaises(ValueError):
            profile(3)
        with self.assertRaises(ValueError):
            modal_energy(np.zeros((3, 10, 2)))
        for f in (np.array([3]), np.array([1, -1])):
            with self.assertRaises(ValueError):
                generator_stats(f)


if __name__ == "__main__":
    unittest.main()
