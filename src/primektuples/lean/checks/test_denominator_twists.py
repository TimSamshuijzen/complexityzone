"""Direct checks of the reciprocal denominator transform and its arithmetic bounds."""
from collections import Counter
import csv
from math import gcd
from pathlib import Path
import unittest

import numpy as np

from constant_direction import radial
from denominator_twists import allowed, packet_stats, profile, support, torus, transform
from even_ratios import triangular_bounds
from fixed_triangles import sample
from gap_averages import denominators
from kloosterman_boxes import slopes, trace
from scalar_ratios import powers


class DenominatorTwistTests(unittest.TestCase):
    def test_denominator_action(self):
        for p, K in ((257, 4), (631, 5), (1297, 6)):
            c = pow(1080, -1, p)
            for d, e in denominators(p, K):
                U, V = slopes(p, d, e, 1, h=1)
                for a in (1, 2, 17, p-1):
                    b = pow(a, -1, p)
                    u, v = slopes(p, a*d % p, b*e % p, 1, h=1)
                    self.assertEqual((u, v), (b*U % p, a*V % p))
                    self.assertEqual((u*v*(d*e)**3+c*c) % p, 0)
                    self.assertEqual((v*e+u*a*a*d) % p, 0)

    def test_axis_fibres(self):
        for p, K in ((257, 4), (631, 5), (1297, 6)):
            orbit = powers(p)
            q = p-1
            logs = support(p, K, orbit)
            products = Counter((d*e) % p for d, e in denominators(p, K))
            ratios = Counter(d*pow(e, -1, p) % p for d, e in denominators(p, K))
            for sign, bound in ((1, max(ratios.values())), (-1, 3*max(products.values()))):
                # Translate both coordinates along the chosen one-dimensional orbit.
                i = np.arange(q)
                rows = (logs[:, 0, None]+i) % q
                cols = (logs[:, 1, None]+sign*i) % q
                hits = np.bincount((rows*q+cols).ravel())
                self.assertLessEqual(hits.max(), bound)

    def test_fourier_correspondence(self):
        # No transpose symmetry assumed here. Both signs have to be included.
        rng = np.random.default_rng(1080)
        for q in (8, 10, 12, 18):
            n = q//2
            F = rng.random((q, q))
            logs = rng.integers(q, size=(11, 2))
            H, T, fourth = transform(F, logs)
            t = np.empty((n, n))
            for j in range(n):
                for h in range(n):
                    t[j, h] = np.mean([F[(u+j-h+s) % q, (v+j+h+s) % q]
                                       for u, v in logs for s in (0, n)])
            np.testing.assert_allclose(T, t, atol=1e-14)
            phase = np.exp(-2j*np.pi*np.outer(np.arange(n), np.arange(n))/n)
            np.testing.assert_allclose(H, phase @ t @ phase.T/n**2, atol=1e-14)
            self.assertLessEqual(np.sum(abs(H)**4), 8*fourth*F.mean()**4+1e-12)

    def test_fourth_moment(self):
        for p, K in ((257, 4), (631, 5)):
            orbit = powers(p)
            logs = support(p, K, orbit)
            q = p-1
            pairs = list(denominators(p, K))
            hits = Counter(((x+u) % q, (y+v) % q) for x, y in logs for u, v in logs)
            direct = sum(t*t for t in hits.values())
            products = Counter((d*b % p, e*c % p) for d, e in pairs for b, c in pairs)
            self.assertLessEqual(direct, 3*sum(t*t for t in products.values()))
            fourth = transform(np.ones((q, q)), logs)[2]
            self.assertAlmostEqual(fourth, direct*q*q/len(logs)**4, places=9)

    def test_windows(self):
        rng = np.random.default_rng(29)
        for n in (6, 9, 10, 13):
            F = rng.random((2*n, 2*n))
            logs = rng.integers(2*n, size=(5, 2))
            H, T, _ = transform(F, logs)
            for a in range(1, n):
                if gcd(a, n) != 1:
                    continue
                for length in range(1, n+1):
                    j = a*np.arange(length) % n
                    ix = (j[:, None]-j) % n
                    joint = H[ix].sum(axis=(0, 1))*n/length**2
                    weights = abs(np.exp(2j*np.pi*np.outer(np.arange(n), j)/n).mean(axis=1))**2
                    direct = weights @ T
                    np.testing.assert_allclose(joint, np.fft.fft(direct)/n, atol=1e-13)
                    self.assertLessEqual(abs(joint).max(), (n/length)*T.mean(axis=1).max()+1e-13)
                    kernel = abs(np.exp(2j*np.pi*np.outer(j, np.arange(n))/n).sum(axis=0))
                    self.assertLessEqual(abs(H[j].sum(axis=0)).max(),
                                         T.mean(axis=1).max()*kernel.mean()+1e-13)
            brute = max(abs(H[(s+np.arange(n//2)) % n].sum(axis=0)).max() for s in range(n))
            self.assertAlmostEqual(packet_stats(H)[-1], brute)

    def test_real_grid(self):
        K, p = 4, 257
        orbit, B, f = powers(p), sample(K)[0], trace(p)
        logs = support(p, K, orbit)
        F = torus(p, K, orbit, B)
        H, T, _ = transform(F, logs)
        np.testing.assert_allclose(F, F.T)
        for j, k in ((0, 0), (3, 5), (10, 0), (0, 1), (12, 17)):
            a = int(orbit[k])
            terms = []
            for d, e in denominators(p, K):
                u, v = slopes(p, a*d % p, pow(a, -1, p)*e % p, 1, h=1)
                values = np.zeros(2)
                if allowed(p, K, u, v):
                    values = radial(p, K, u, v, f, B, orbit[[j, j+128]]).sum(axis=1)
                terms.append(values**2)
            self.assertAlmostEqual(T[j, k], np.mean(terms), places=14)
        np.testing.assert_allclose(H.sum(axis=1), np.fft.fft(T[:, 0])/128, atol=1e-14)
        np.testing.assert_allclose(H.sum(axis=0), np.fft.fft(T[0])/128, atol=1e-14)
        self.assertAlmostEqual(np.max(abs(H.sum(axis=0))), T[0].mean(), places=14)
        self.assertEqual(F[0, 0], 0.)

    def test_mixed_and_slanted(self):
        # All intercepts and slopes of the complete lines, then every short generator.
        rng = np.random.default_rng(1080)
        for n in (9, 12, 17):
            logs = rng.integers(2*n, size=(7, 2))
            H, T, _ = transform(rng.random((2*n, 2*n)), logs)
            j = np.arange(n)
            for s in range(n):
                lines = H[j[:, None], (j+s*j[:, None]) % n].sum(axis=0)
                np.testing.assert_allclose(lines, np.fft.fft(T[-s*j % n, j])/n, atol=1e-14)
            length = (n+2)//3
            k = np.arange(1, length)
            mixed = H[:, 1:].sum(axis=1)
            for a, bound in zip((u for u in range(n) if gcd(u, n) == 1),
                                triangular_bounds(T, length)):
                residual = 2*n/length**2 * ((length-k) @ mixed[a*k % n].real)
                expected = bound[0]-bound.mean()-n/length*(T[:, 0].mean()-T.mean())
                self.assertAlmostEqual(residual, expected, places=12)

    def test_multiplicity_model(self):
        # Include deliberate repeated input pairs, so this is not the indicator.
        q = 30
        logs = np.array([[1, 2], [1, 2], [2, 1], [6, 11], [14, 3]])
        F = np.zeros((q, q))
        np.add.at(F, tuple(logs.T), 1)
        np.add.at(F, tuple((logs.T+q//2) % q), 1)
        H, T, _ = transform(F, logs)
        np.testing.assert_allclose(H.imag, 0, atol=1e-14)
        self.assertGreaterEqual(H.real.min(), -1e-14)
        self.assertGreater(T[0, 0], 1)

    def test_support_obstruction(self):
        p, K = 257, 4
        logs = support(p, K, powers(p))
        F = np.zeros((p-1, p-1))
        for u, v in logs:
            F[u, v] = F[(u+128) % 256, (v+128) % 256] = 1.
        np.testing.assert_allclose(F, F.T)
        H, T, _ = transform(F, logs)
        self.assertAlmostEqual(T[0, 0], 1.)
        self.assertAlmostEqual(H.sum().real, 1.)
        self.assertTrue(np.all(triangular_bounds(np.maximum(T, 0), 32)[:, 0] >= 1-1e-12))

    def test_archives(self):
        with Path(__file__).with_name("denominator_twists.csv").open() as stream:
            rows = list(csv.DictReader(stream))
        with Path(__file__).with_name("constant_direction.csv").open() as stream:
            prev = list(csv.DictReader(stream))
        self.assertEqual([int(row["K"]) for row in rows], [4, 5, 6])
        for row, old in zip(rows, prev):
            self.assertAlmostEqual(float(row["fixed"]), float(old["fixed_total"]), places=14)
            self.assertAlmostEqual(float(row["gap_mean"]), float(old["character_diagonal"]),
                                   places=14)
            self.assertAlmostEqual(float(row["product_mean"]), float(row["zero_column"]),
                                   places=14)
            self.assertLessEqual(float(row["fixed"]), float(row["best_bound"]))
            if int(row["K"]) == 4:
                np.testing.assert_allclose(np.array(list(row.values()), float),
                                           np.array(profile(4), float), atol=1e-14)


if __name__ == "__main__":
    unittest.main()
