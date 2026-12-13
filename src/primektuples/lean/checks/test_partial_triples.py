"""Cross-checks for the signed partial-orbit calculation and direction means."""
from collections import defaultdict
from math import gcd
from pathlib import Path
import unittest

import numpy as np

from mobius_squares import archived
from partial_triples import add_masks, decompose, masks, rows
from scalar_ratios import powers


class PartialTripleTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = dict(archived())
        cls.table = np.loadtxt(Path(__file__).with_name("partial_triples_by_det.csv"),
                               delimiter=",", skiprows=1)

    def test_mask_and_odd_element(self):
        for K, C in self.data.items():
            p, k = len(C), len(C)//6
            g = powers(p)
            if p % 6 != 1:
                with self.assertRaises(ValueError):
                    masks(K, p, g)
                continue
            test, occ = masks(K, p, g)
            np.testing.assert_array_equal(test.reshape(3, k).sum(axis=0), 0)
            self.assertEqual(occ[0], 0)
            a = (C[g]+C[-g])[:3*k]
            total = 0.
            for i in range(k):
                w, v = test[i::k], a[i::k]
                if not w.any():
                    self.assertIn(occ[i], (0, 3))
                    continue
                j = np.argmax(abs(w))
                self.assertEqual(abs(w[j]), 2)
                total += np.sign(w[j])*(3*v[j]-v.sum())/3
            self.assertAlmostEqual(total, test @ a/3, places=16)

    def test_determinants(self):
        for K in (5, 6, 8):
            grid = [(x, y) for x in range(K, 2*K) for y in range(K, 2*K)]
            for x, y in grid:
                j = gcd(x, y)
                d = np.array([x*v-y*u for u, v in grid])
                self.assertTrue(all(r % j == 0 for r in d))
                self.assertTrue(all(bool(r) or (x//j, y//j) == (u//gcd(u, v), v//gcd(u, v))
                                    for r, (u, v) in zip(d, grid)))
                for R in (1, 2, K):
                    self.assertLessEqual(np.sum((0 < abs(d)) & (abs(d) <= R)), 4*R)

    def test_direction_cosets(self):
        # Include directions with a zero label and check one column in the field.
        p, K = 631, 5
        g = powers(p)
        test, occ = masks(K, p, g)
        log = np.full(p, -1, dtype=int)
        log[g] = np.arange(p-1) % (p//2)
        for parity in (0, 1):
            means = np.zeros((2, 2, 2), dtype=int)
            direct = np.zeros(2, dtype=int)
            for t in map(int, g[parity::2]):
                a, b = 2*(6-5*t) % p, 4*(5-8*t) % p
                add_masks(means, log[[a, b]], test, occ)
                if a*b:
                    r = log[b*pow(a, -1, p) % p]
                    if occ[r] in (1, 2):
                        direct[occ[r]-1] += test[r]
            np.testing.assert_array_equal(means[:, 0, 1], direct)
            np.testing.assert_array_equal(means[:, 1, 0], direct)

    def test_mobius_cycle(self):
        p = 631
        g = powers(p)
        root = int(g[(p-1)//3])
        self.assertEqual((root**2+root+1) % p, 0)
        # f(t) = (5-8t)/(6-5t), including the point at infinity.
        def frac(t):
            a, b = (-8, -5) if t == p else (5-8*t, 6-5*t)
            return p if b % p == 0 else a*pow(b, -1, p) % p
        f = np.array([frac(t) for t in range(p+1)])
        self.assertEqual(len(set(f)), p+1)
        T = np.argsort(f)[np.where(f == p, p, root*f % p)]
        np.testing.assert_array_equal(T[T[T]], np.arange(p+1))
        self.assertEqual(np.count_nonzero(T == np.arange(p+1)), 2)
        w, s = np.random.default_rng(1080).normal(size=(2, p+1))
        self.assertAlmostEqual(w @ (s[T]+s[T[T]]-2*s), s @ (w[T]+w[T[T]]-2*w), places=11)

    def test_weighted_energy(self):
        p = 631
        x = list(range(1, 20))
        y = list(range(1, 27))
        u, v = np.random.default_rng(p).normal(size=(2, 30))
        ratios, products = defaultdict(float), defaultdict(float)
        for a in x:
            for b in y:
                ratios[a*pow(b, -1, p) % p] += u[a]*v[b]
                products[a*b % p] += u[a]*v[b]
        self.assertAlmostEqual(sum(t*t for t in ratios.values()),
                               sum(t*t for t in products.values()), places=10)

    def test_archive(self):
        self.assertEqual(set(self.table[:, 0]), {5, 6, 8})
        for K in (5, 6, 8):
            C = self.data[K]
            g = powers(len(C))
            test, occ = masks(K, len(C), g)
            a = (C[g]+C[-g])[:len(C)//2]
            table = self.table[self.table[:, 0] == K]
            np.testing.assert_allclose(table[:, 4:9].sum(axis=0), decompose(a, test, occ),
                                       atol=1e-16)
            np.testing.assert_allclose(table[:, 6], table[:, 4]+table[:, 5], atol=1e-16)
            np.testing.assert_allclose(table[:, 6], table[:, 7]+table[:, 8], atol=1e-16)
            np.testing.assert_array_equal(table[table[:, 3] == 0, 9:], 0.)
            if K == 5:
                np.testing.assert_allclose(list(rows(K, C)), table, rtol=1e-9, atol=1e-16)


if __name__ == "__main__":
    unittest.main()
