"""Checks for Parseval, primitive lifts and the complete triangle sums."""
from collections import Counter
import csv
from math import gcd
from pathlib import Path
import unittest

import numpy as np

from gap_character_moment import by_gcd, profile, spectrum, triangular
from kloosterman_boxes import trace
from scalar_ratios import all_gaps, powers


class GapCharacterMomentTests(unittest.TestCase):
    def test_triangular_primitive_and_extra(self):
        for L in (11, 40, 100):
            for a, c in ((2, 5), (5, 11), (7, 13)):
                lifted = Counter(triangular(L, a, c))
                direct = Counter((j, k, gcd(j, k)) for j in range(a, L+1, a)
                                 for k in range(1, L+1)
                                 if k != j and j//a % c and gcd(j//a, k) == 1)
                self.assertEqual(lifted, direct)
                self.assertTrue(all(g in (1, a) for j, k, g in lifted))

    def test_gcd_inversion(self):
        p = 43
        t = powers(p)
        log = np.zeros(p, dtype=int)
        log[t] = np.arange(p-1)
        js = [1, 2, 4, 5, 8, 10, 11, 12]
        B = np.random.default_rng(413).normal(size=(p-1, 11))
        result = by_gcd(B, js, log)
        direct = np.zeros_like(result)
        for j in js:
            for k in js:
                if j != k:
                    direct[gcd(j, k)] += np.sum(B[log[t*j % p]]*B[log[t*k % p]], axis=1)
        np.testing.assert_allclose(result, direct, atol=1e-11)

    def test_spectrum_in_order(self):
        for K in (3, 4):
            parts, lines, log = spectrum(K)
            (_, off), _ = all_gaps(K)
            U = parts.sum(axis=0)
            np.testing.assert_allclose(U[log[1:]], off, atol=1e-11)
            coeff = np.fft.ifft(U)
            np.testing.assert_allclose(coeff[1::2], 0, atol=1e-11)
            self.assertAlmostEqual(np.sum(abs(coeff)**2), np.mean(off**2))
            self.assertAlmostEqual(np.mean(abs(np.fft.ifft(lines, axis=1))**2)*len(U),
                                   np.mean(lines**2))

    def test_triangle_fourier(self):
        p = 43
        x = np.arange(p)
        f = trace(p)
        H = lambda c: f[x[:, None]*np.array(c) % p].prod(axis=1)
        for a, b, c in ((1, 3, 1), (2, 1, 4), (5, 4, 3)):
            R, T = H([1, 6, 3, 4]), H([1, 7, 2, 6])
            G = R*T[a*x % p]
            direct = np.sum(G[:, None]*R*T[(b*x[:, None]+c*x) % p])
            F = np.fft.fft
            dual = np.sum(F(G)[-b*x % p]*F(R)[-c*x % p]*F(T))/p
            self.assertAlmostEqual(direct, dual)

    def test_side_correlation(self):
        p = 19
        t = np.arange(p)
        f = trace(p)
        g, w = f*f[3*t % p], f*f[4*t % p]

        def sides(z, h, k):
            return z*z[(t+h) % p]*z[(t+k) % p]*z[(t+h+k) % p]

        h, k, s, u, a, b = 2, 5, 1, 6, 3, 8
        R, T = sides(g, s*h, s*a*k), sides(w, u*h, u*b*k)
        direct = (R[s*(t[:, None]+a*t) % p]*T[u*(t[:, None]+b*t) % p]).mean()
        self.assertAlmostEqual(direct, R.mean()*T.mean())

    def test_archive(self):
        with Path(__file__).with_name("gap_character_moment.csv").open() as f:
            rows = list(csv.reader(f))[1:]
        for row in rows:
            K = int(row[0])
            self.assertLess(float(row[5]), float(row[2]))
            if K <= 5:
                np.testing.assert_allclose(np.array(row, float), np.array(profile(K), float),
                                           atol=1e-12)

    def test_empty(self):
        with self.assertRaises(ValueError):
            spectrum(2)


if __name__ == "__main__":
    unittest.main()
