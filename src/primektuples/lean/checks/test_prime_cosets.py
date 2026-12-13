"""Checks for prime order projections, cyclic shifts and interval witnesses."""
import csv
from io import StringIO
from math import gcd, isqrt
from pathlib import Path
import unittest

import numpy as np

from common_heights import heights
from mobius_squares import archived
from phase_zero import centered, lists
from prime_cosets import group, interval_counts, output, parts, prime_orders, tables
from scalar_ratios import powers


class PrimeCosetTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = dict(archived())

    def test_orders(self):
        self.assertEqual(list(prime_orders(1)), [])
        self.assertEqual(list(prime_orders(2**6 * 3**4 * 11**2)), [2, 3, 11])
        self.assertEqual(list(prime_orders(2049)), [3, 683])

    def test_kernel_and_center(self):
        rng = np.random.default_rng(1080)
        for k, L in [(2, 6), (7, 1), (17, 4)]:
            x = rng.normal(size=k*L)
            y = rng.integers(0, 2, size=k*L)
            a, s, terms, shifts = parts(x, y, k)
            x[::k] += 300.
            y[::k] = 97
            x += 2.
            _, _, t, q = parts(x, y, k)
            np.testing.assert_allclose(t, terms, atol=1e-14)
            np.testing.assert_allclose(q, shifts, atol=1e-14)
            self.assertAlmostEqual(terms.sum(), shifts.mean())
            self.assertLessEqual(abs(terms.sum()), abs(terms).sum()+1e-14)
            self.assertAlmostEqual(terms.sum(), a[1:] @ centered(s[1:])/L)

    def test_actual_multipliers(self):
        for K in (7, 8):
            C = self.data[K]
            p, n = len(C), len(C)//2
            g = powers(p)[:n]
            k = max(prime_orders(n))
            h = heights(p)
            a = C[g]+C[-g]
            _, _, terms, shifts = parts(a, (K < h[g]) & (h[g] <= isqrt(p)//2), k)
            # Work in the field directly, with no cyclic shifts of the array.
            use = np.array([pow(int(z), 2*(n//k), p) != 1 for z in g])
            for q, u in zip(shifts, g[::k]):
                height = h[u*g[use] % p]
                y = (K < height) & (height <= isqrt(p)//2)
                self.assertAlmostEqual(q, centered(a[use]) @ centered(y), places=16)
            if n//k == 3:
                self.assertEqual(len(shifts), 3)
                for z in g[k::k]:
                    self.assertGreaterEqual(3*int(h[z])**2, p)
                self.assertAlmostEqual(3*terms.sum(), shifts[0]+2*shifts[1], places=16)
                E, B, orders, _ = lists(K, C)
                mask = orders % 3 == 0
                self.assertAlmostEqual(terms.sum()-shifts[0], -E[mask] @ B[mask]/n, places=16)

    def test_partial_cosets(self):
        for K in (7, 8):
            C = self.data[K]
            p, n = len(C), len(C)//2
            g = powers(p)[:n]
            k = max(prime_orders(n))
            L = n//k
            a = C[g]+C[-g]
            h = heights(p)[g]
            b = ((K < h) & (h <= isqrt(p)//2)).astype(int)
            rows = {r[4]: r for mode, r in tables(K, C)
                    if mode == "occupancy" and r[2] == k}
            expected = np.zeros(L+1)
            for i in range(1, k):
                x, y = a[i::k], b[i::k]
                # Independent pair formula, counting each unordered pair once.
                expected[y.sum()] -= sum((x[u]-x[v])*(y[u]-y[v])/L
                                          for u in range(L) for v in range(u))
            for r, row in rows.items():
                self.assertAlmostEqual(expected[r], row[-2], places=16)
                if r in (0, L):
                    self.assertEqual(row[-1], 0.)

    def test_generator(self):
        for K, C in self.data.items():
            n = len(C)-1
            g = powers(len(C))
            r = next(i for i in range(3, n, 2) if gcd(i, n) == 1)
            rows = lambda orbit: [row for key, row in tables(K, C, orbit) if key != "shifts"]
            np.testing.assert_allclose(rows_flat(rows(g)), rows_flat(rows(g[np.arange(n)*r % n])),
                                       atol=1e-14)

    def test_interval_multiplicities(self):
        for K, C in self.data.items():
            p = len(C)
            _, _, _, log = lists(K, C)
            h = heights(p)[powers(p)[:p//2]]
            for k in prime_orders(p//2):
                for X in (0, 1, K, isqrt(p)//2):
                    np.testing.assert_array_equal(interval_counts(log, k, X), group(X//h, k))

    def test_zero_principal_example(self):
        for K in (5, 7, 8):
            C = self.data[K]
            p, n = len(C), len(C)//2
            k = max(prime_orders(n))
            _, B, order, log = lists(K, C)
            X = isqrt(p)//2
            f = np.bincount(log[1:X+1], minlength=n)
            # Average (f - translate(f))/sqrt(2n) over a uniform translation.
            # Only the k frequencies factoring through the quotient are needed.
            z = np.fft.fft(group(f, k))
            E = np.zeros(k)
            for i in range(k):
                w = z-np.fft.fft(np.roll(group(f, k), i))
                E += abs(w)**2/(2*n*k)
            self.assertAlmostEqual(E[0], 0.)
            np.testing.assert_allclose(E[1:], abs(z[1:])**2/n, atol=1e-14)
            cov = centered(E[1:]) @ centered(B[order == k])/n
            summary = next(row for key, row in tables(K, C) if key == "summary" and row[2] == k)
            self.assertAlmostEqual(cov, summary[-3], places=13)

    def test_archives_and_integer_floor(self):
        for key in ("summary", "occupancy", "intervals"):
            stream = StringIO()
            output(key, csv.writer(stream, lineterminator="\n"))
            path = Path(__file__).with_name(f"prime_cosets_{key}.csv")
            saved = list(csv.reader(path.read_text().splitlines()))
            actual = list(csv.reader(stream.getvalue().splitlines()))
            self.assertEqual(saved[0], actual[0])
            nums = lambda rows: np.array(rows[1:], dtype=float)
            np.testing.assert_allclose(nums(actual), nums(saved), atol=1e-15, rtol=1e-10)
            if key == "summary":
                for row in nums(actual):
                    self.assertGreaterEqual(row[-2]+1e-14, row[-1])
                    if row[2] <= 3:
                        self.assertEqual(row[-2], 0.)
                    if row[2] in (241, 683):
                        self.assertGreater(row[-1], 0.008)


def rows_flat(rows):
    return [x for row in rows for x in row]


if __name__ == "__main__":
    unittest.main()
