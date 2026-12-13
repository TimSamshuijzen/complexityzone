"""Cross-checks for the centered character calculation at phase zero."""
import csv
from itertools import permutations
from math import gcd, isqrt
from pathlib import Path
import unittest

import numpy as np

from common_heights import heights
from mobius_squares import archived, phase_values, square_rows
from phase_zero import HEADERS, centered, classes, decompose, lists, rows, tables, weights
from scalar_ratios import powers
from single_twist import mobius


class PhaseZeroTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = dict(archived())

    def test_direct_characters(self):
        for K, C in self.data.items():
            p, n = len(C), len(C)//2
            g = powers(p)
            h = heights(p)[g]
            band = (h > K) & (h <= isqrt(p)//2)
            E, B, orders, _ = lists(K, C, g)
            for j in (0, 1, 5, n//2, n-1):
                chi = np.exp(-2j*np.pi*((j*np.arange(p-1)) % n)/n)
                self.assertAlmostEqual(chi @ C[g], E[j], places=13)
                self.assertAlmostEqual(chi[band].sum()/2, B[j], places=9)
                self.assertEqual(orders[j], n//gcd(j, n))
            self.assertAlmostEqual(B[1:].sum(), -B[0], places=9)
            self.assertAlmostEqual(E.mean(), C[1]+C[-1], places=14)
            self.assertAlmostEqual(E@B/n, phase_values(K, C)[0], places=14)

    def test_generator_change(self):
        for K, C in self.data.items():
            n = len(C)//2
            g = powers(len(C))
            k = next(k for k in range(3, 2*n, 2) if gcd(k, 2*n) == 1)
            E, B, orders, _ = lists(K, C, g)
            x, y, d, _ = lists(K, C, g[np.arange(2*n)*k % (2*n)])
            idx = np.arange(n)*pow(k, -1, n) % n
            np.testing.assert_allclose(x, E[idx], atol=1e-14)
            np.testing.assert_allclose(y, B[idx], atol=1e-10)
            np.testing.assert_array_equal(d, orders[idx])
            np.testing.assert_allclose(list(classes(x, y, d)), list(classes(E, B, orders)),
                                       atol=1e-11)

    def test_energies_from_vector(self):
        # A nonconstant real vector exercises both signs and conjugate pairs.
        p, K = 257, 4
        v = np.random.default_rng(1080).normal(size=p)
        a = np.arange(1, p)
        C = np.r_[0., [v[a] @ v[a*b % p] for b in a]]
        E, B, _, _ = lists(K, C)
        expected = abs(np.fft.fft(v[powers(p)])[::2])**2
        np.testing.assert_allclose(E, expected, atol=1e-10)
        principal, flat, residual = decompose(E, B)
        self.assertAlmostEqual(principal+flat+residual, phase_values(K, C)[0], places=10)

    def test_order_projection(self):
        for K, C in self.data.items():
            n = len(C)//2
            g = powers(len(C))[:n]
            E, B, orders, _ = lists(K, C)
            h = heights(len(C))[g]
            band = (h > K) & (h <= isqrt(len(C))//2)
            for d in np.unique(orders):
                use = d % orders == 0
                self.assertAlmostEqual(E[use].sum()/d, (C[g]+C[-g])[::d].sum(), places=14)
                self.assertAlmostEqual(B[use].sum()/d, band[::d].sum(), places=10)

    def test_order_kernel(self):
        for K, C in self.data.items():
            n = len(C)//2
            g = powers(len(C))[:n]
            A = C[g]+C[-g]
            h = heights(len(C))[g]
            band = (h > K) & (h <= isqrt(len(C))//2)
            E, B, orders, _ = lists(K, C)
            for k in np.unique(orders[1:]):
                # Ramanujan sums from the divisor formula, independent of the FFT.
                r = np.zeros(k, dtype=int)
                mu = mobius(int(k))
                for d in range(1, k+1):
                    if k % d == 0:
                        r[::d] += d*mu[k//d]
                t = np.arange(n) % k
                a = np.bincount(t, weights=A)
                b = np.bincount(t, weights=band.astype(float))
                conv = sum(b[i]*(a @ np.roll(r, i)) for i in np.flatnonzero(b))
                cov = conv - (a @ r)*(b @ r)/r[0]
                actual = centered(E[orders == k]) @ centered(B[orders == k])
                self.assertAlmostEqual(actual, cov, places=12)
                if r[0] == k-1:
                    self.assertAlmostEqual(actual, k*(centered(a[1:]) @ centered(b[1:])), places=12)

    def test_permutation_rms(self):
        # All six relabelings of the three conjugate pairs of order seven.
        E = np.array([3., 1., 3., 7., 7., 3., 1.])
        B = np.array([0., 4., -3., -1., -1., -3., 4.])
        order = np.array([1, 7, 7, 7, 7, 7, 7])
        row, = classes(E, B, order)
        values = [2*centered(E[1:4]) @ centered(np.array(b))/7
                  for b in permutations(B[1:4])]
        self.assertAlmostEqual(row[-2], 2*abs(centered(E[1:4])*B[1:4]).sum()/7)
        self.assertAlmostEqual(np.mean(values), 0.)
        self.assertAlmostEqual(np.std(values), row[-1])

    def test_two_baselines(self):
        p, K = 257, 4
        # The constant vector has only principal energy. A point mass has flat energies.
        for C in (np.r_[0., np.full(p-1, 1/(p-1))], np.eye(1, p, k=1).ravel()):
            E, B, _, _ = lists(K, C)
            main, mean, cov = decompose(E, B)
            self.assertAlmostEqual(cov, 0.)
            self.assertAlmostEqual(main, B[0]/len(B))
            self.assertAlmostEqual(mean, -B[0]*C[1]/len(B) if C[1] == 1 else 0.)

    def test_mobius_scales(self):
        for K, C in self.data.items():
            E, B, _, log = lists(K, C)
            result = 0.
            for (d, mu, w), row in zip(weights(K, len(C), log), square_rows(K, C), strict=True):
                self.assertEqual((d, mu), row[2:4])
                self.assertAlmostEqual(E@w/len(E), row[6]-row[7], places=14)
                result += decompose(E, mu*w)[-1]
            self.assertAlmostEqual(result, decompose(E, B)[-1], places=14)

    def test_power_sums(self):
        # Distinct top roots count with squared integer coefficients.
        for n in (30, 600):
            r = np.arange(1, n+1)
            z = 2*np.exp(2j*np.pi*r/3)-3*(-1.)**r + 0.5**r
            self.assertLessEqual(abs(np.mean(abs(z)**2)-13), 11/n)

    def test_anchor_directions(self):
        p = 41
        for x, y, u, v in ((1, 2, 3, 4), (5, 6, 5, 6), (1, 2, 3, 6)):
            values = [(x+t*y)*pow(u+t*v, -1, p) % p for t in range(1, p)
                      if (u+t*v) % p and (x+t*y) % p]
            self.assertEqual(len(set(values)), len(values) if x*v != y*u else 1)

    def test_archive(self):
        for name in ("summary", "orders", "divisors"):
            path = Path(__file__).with_name("phase_zero_"+name+".csv")
            with path.open() as f:
                header, *data = csv.reader(f)
            self.assertEqual(header, HEADERS[name].split(","))
            np.testing.assert_allclose(np.asarray(data, dtype=float), list(rows(name)),
                                       rtol=2e-12, atol=1e-15)
        self.assertEqual(sum(1 for _ in rows("characters")), sum(len(c)//2 for c in self.data.values()))
        with self.assertRaises(ValueError):
            tables(8, np.zeros(13))


if __name__ == "__main__":
    unittest.main()
