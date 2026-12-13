"""Direct checks of the common-cell height calculation and projection estimates."""
from collections import Counter
import csv
from itertools import product
from math import gcd
from pathlib import Path
import unittest

import numpy as np

from common_heights import aggregate, bands, compressed_slots, heights, profile
from cubic_lines import scales, slots
from fixed_triangles import sample
from kloosterman_boxes import trace
from scalar_ratios import powers


class CommonHeightTests(unittest.TestCase):
    def test_height(self):
        for p in (13, 29, 257, 631, 1297):
            h = heights(p)
            inv = np.array([pow(i, -1, p) for i in range(1, p)])
            np.testing.assert_array_equal(h[1:], h[inv])
            np.testing.assert_array_equal(h[1:], h[:0:-1])
            for H in range(1, min(9, p)):
                direct = {a*pow(b, -1, p) % p for a in range(-H, H+1)
                          for b in range(1, H+1) if a and gcd(a, b) == 1}
                self.assertEqual(set(np.flatnonzero(h <= H)), direct)

    def test_compressed(self):
        p, K, tau = 257, 4, 13
        f, B = trace(p), sample(K)[0]
        coeff, inv, centers, node = compressed_slots(p, K, B)
        raw = slots(p, K, B)
        np.testing.assert_array_equal(coeff[inv], raw)
        np.testing.assert_array_equal(centers[node], inv[:, [0, 7, 11]])
        labels = (tau*coeff[:, 1]-tau*tau*coeff[:, 0]) % p
        a, mass = scales(p, K, powers(p), tau)
        F = f[a[:, None]*labels % p]
        V = aggregate(p, F, labels, inv, node, len(centers))
        expanded = (tau*raw[:, :, 1]-tau*tau*raw[:, :, 0]) % p
        clean = np.array([len(set(row)) == 15 for row in expanded])
        expected = np.zeros_like(V)
        for k, scale in enumerate(a):
            y = f[scale*expanded % p]
            np.add.at(expected[k], node[clean], y[clean, 0]*y[clean].prod(axis=1))
        np.testing.assert_allclose(V, expected, atol=1e-10)
        for threshold in (1, 2, 4, 7):
            h = heights(p)
            reciprocal = np.array([0]+[pow(i, -1, p) for i in range(1, p)])
            z = labels[centers]
            gram = V.T @ (mass[:, None]*V)
            raw_abs = abs(V).T @ (mass[:, None]*abs(V))
            hist = bands(p, h, reciprocal, z, gram, raw_abs)
            grid = h[reciprocal[z][:, None, :, None]*z[None, :, None, :] % p]
            for idx, values in ((0, grid[:, :, 0, 0]), (2, grid.min(axis=(2, 3)))):
                ok = values > threshold
                np.testing.assert_allclose(hist[threshold+1:, idx:idx+2].sum(axis=0),
                                           [gram[ok].sum(), raw_abs[ok].sum()], atol=1e-10)

    def test_projection_variance(self):
        # Keep all multiplicities, including the non-reduced height pairs.
        p, K, H = 41, 3, 5
        points = Counter()
        for x, y, m, a, b in product(range(K, 2*K), range(K, 2*K), range(1, 10),
                                      range(1, H+1), range(1, H+1)):
            scale = m*a*pow(b, -1, p)
            points[x*scale % p, y*scale % p] += 1
        total = sum(points.values())
        variance = 0
        for tau in range(p):
            bins = Counter()
            for (x, y), w in points.items():
                bins[(y-tau*x) % p] += w
            variance += p*sum(v*v for v in bins.values())-total**2
        vertical = Counter()
        for (x, y), w in points.items():
            vertical[x] += w
        self.assertEqual(variance, p*p*sum(w*w for w in points.values())
                         -p*sum(w*w for w in vertical.values()))

    def test_translated_ratio_set(self):
        # A nonsymmetric set exercises the two different projection multisets.
        p, omega = 41, (2, 7, 9, 18)
        factors = [k*l % p for k in (2, 3) for l in range(1, 8)]
        ratio = lambda a, b: a*pow(b, -1, p) % p
        r = Counter(ratio(i, j) for i, j in product(factors, repeat=2))
        s = Counter(ratio(i, j) for i, j in product(omega, repeat=2))
        collisions = sum(n*n for n in Counter(a*b % p for a, b
                                               in product(factors, omega)).values())
        self.assertEqual(collisions, sum(r[a]*s[a] for a in r))
        self.assertLessEqual(collisions**2, sum(n*n for n in r.values())*len(omega)**3)
        left = [3, 5, 5, 16, 29]
        right = [7, 5, 7, 11, 3]
        rows = Counter(ratio(v, a) for v, a in product(right, omega))
        cols = Counter(u*a % p for u, a in product(left, omega))
        for c in range(1, p):
            hits = np.array([[c*ratio(v, u) % p in omega for v in right] for u in left])
            np.testing.assert_array_equal(hits.sum(axis=1), [rows[ratio(u, c)] for u in left])
            np.testing.assert_array_equal(hits.sum(axis=0), [cols[c*v % p] for v in right])

    def test_lattice_split(self):
        # If every pair of lattice solutions is proportional, the small
        # primitive generator and its multiples give the entire count.
        p = 101
        for U, V in ((12, 4), (30, 8), (70, 8)):
            for rho in range(1, p):
                pairs = [(u, v) for u, v in product(range(-U, U+1), range(1, V+1))
                         if (u-rho*v) % p == 0]
                if not pairs:
                    continue
                x, y = min(pairs, key=lambda pair: pair[1])
                if all(u*y == v*x for u, v in pairs):
                    self.assertEqual(len(pairs), min(U//abs(x), V//y))
                    self.assertEqual(gcd(x, y), 1)
                else:
                    self.assertLessEqual(len(pairs), 16*U*V/p)

    def test_intercept_exceptions(self):
        p = 11
        for y, Y, a, b in product(range(p), range(p), range(1, p), range(1, p)):
            if y == Y:
                continue
            if {a*y % p, a*Y % p} == {b*y % p, b*Y % p}:
                self.assertIn(b, (a, p-a))

    def test_sixth_exchange(self):
        # Three choices of each of six private coordinates, with unequal columns.
        rng = np.random.default_rng(42)
        anchor = rng.normal(size=(5, 2))
        private = rng.normal(size=(6, 5, 3))
        lhs = 0.
        for x in product(range(3), repeat=6):
            row = np.prod([private[j, :, k] for j, k in enumerate(x)], axis=0)
            lhs += np.sum((row @ anchor)**2)
        rhs = np.sum((anchor @ anchor.T)*np.prod([z @ z.T for z in private], axis=0))
        np.testing.assert_allclose(lhs, rhs, rtol=1e-12)

    def test_exponents(self):
        # Exponents are in units of 1/9. An edge meeting a private cell
        # only allows the small set, even if its other endpoint is central.
        for h in range(2, 7):
            # A mixed intersection includes a small-set test on each side.
            # At h=2 its label and one other determine all parallel labels.
            rigid = 9*min(6, h+2)
            self.assertLessEqual(19+4*(h-1), rigid)
            if h == 2:
                self.assertLessEqual(4, 9)  # a single edge
            else:
                self.assertLessEqual(2*19+4*(h-2), rigid)
                self.assertLessEqual(19+4*(h-2), 9*min(4, h))
            if h in (4, 6):
                self.assertLessEqual(19+4*(h//2-1), 9*min(3, h-1))

    def test_mobius_height_band(self):
        from single_twist import mobius

        for p, K in ((41, 2), (257, 4), (631, 5), (1297, 6)):
            H = int(np.sqrt(p)/2)
            v = np.random.default_rng(p).integers(-7, 8, size=p)
            x = np.arange(1, p)
            mu = mobius(H)
            # Twice the sum over all fractions, before imposing coprimality.
            square = [0]
            bucket = np.zeros_like(x)
            for a in range(1, H+1):
                bucket += v[a*x % p]+v[-a*x % p]
                square.append(int(bucket @ bucket))
            h = heights(p)
            direct = sum(int(v[x] @ v[a*x % p]) for a in x if K < h[a] <= H)
            inverted = sum(int(mu[d])*(square[H//d]-square[K//d]) for d in range(1, H+1))
            self.assertEqual(inverted, 2*direct)
            self.assertEqual(sum(int(mu[d])*(H//d-K//d) for d in range(1, H+1)), 0)

    def test_archive(self):
        with Path(__file__).with_name("common_heights.csv").open() as f:
            data = np.array(list(csv.reader(f))[1:], float)
        with Path(__file__).with_name("cubic_collisions.csv").open() as f:
            reference = next(csv.DictReader(f))
        for K in (4, 5, 6):
            rows = data[data[:, 0] == K]
            self.assertEqual(rows[:, 3].sum(), rows[0, 1]-1)
            np.testing.assert_allclose(rows[:, 4:6].sum(axis=0), rows[:, 6:8].sum(axis=0),
                                       atol=1e-14)
            self.assertTrue(np.all(abs(rows[:, 4]) <= rows[:, 5]+1e-14))
            self.assertTrue(np.all(abs(rows[:, 6]) <= rows[:, 7]+1e-14))
            if K == 4:
                self.assertAlmostEqual(rows[:, 4].sum(), float(reference["clean"]), places=14)
                self.assertAlmostEqual(rows[:, 8].sum(), float(reference["first_slot_hit"]),
                                       places=14)
                np.testing.assert_allclose(rows, np.array(profile(4), float), atol=1e-14)
        with self.assertRaises(ValueError):
            profile(3)


if __name__ == "__main__":
    unittest.main()
