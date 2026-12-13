"""Direct checks of the cubic line, the 15 input labels and simultaneous hits."""
from collections import Counter
import csv
from itertools import permutations
from pathlib import Path
import unittest

import numpy as np

from cubic_lines import (collision_profile, direct_line, disjoint_mask, line_values,
                         profile, scales, slots)
from denominator_twists import allowed, support, transform
from even_ratios import triangular_bounds
from fixed_triangles import sample
from gap_averages import denominators
from kloosterman_boxes import slopes, trace
from scalar_ratios import powers
from shared_cells import line_data


class CubicLineTests(unittest.TestCase):
    def test_completion_and_signs(self):
        for p, K in ((257, 4), (631, 5)):
            orbit = powers(p)
            expected = Counter()
            pairs = list(denominators(p, K))
            for d, e in pairs:
                for a in map(int, orbit[:len(orbit)//2]):
                    u, v = slopes(p, a*a*d % p, e, 1, h=2)
                    expected[u, v] += 1
                    expected[-u % p, -v % p] += 1
            actual = Counter()
            for t in map(int, orbit):
                a, mass = scales(p, K, orbit, t)
                for c, m in zip(map(int, a), mass):
                    actual[-c*t*t % p, c*t % p] += round(m*len(pairs)*len(orbit))
            self.assertEqual(expected, actual)

    def test_lines(self):
        rng = np.random.default_rng(1080)
        p, K = 257, 4
        orbit = powers(p)
        logs = support(p, K, orbit)
        F = rng.random((p-1, p-1))
        F += F.T
        H, T, _ = transform(F, logs)
        plus = line_values(H, T, 3)
        np.testing.assert_allclose(plus, line_values(H, T, -3), atol=1e-14)
        self.assertAlmostEqual(plus[0], direct_line(F, logs))
        self.assertAlmostEqual(plus.mean(), T.mean())
        n = len(plus)
        length = n//4
        bounds = triangular_bounds(plus[:, None], length)[:, 0]
        for a, bound in zip(range(1, n, 2), bounds):
            j = (a*np.arange(length)) % n
            ix = (j[:, None]-j) % n
            expected = H[ix, 3*ix % n].sum()*n/length**2
            self.assertAlmostEqual(expected.real, bound, places=12)
            self.assertAlmostEqual(expected.imag, 0)
            self.assertGreaterEqual(bound+1e-13, plus[0])

    def test_shape_values(self):
        for p, K in ((257, 4), (631, 5)):
            f, B = trace(p), sample(K)[0]
            X = slots(p, K, B)
            self.assertEqual(X.shape, (len(B)*(K*(K-1)*(K-2))**2, 15, 2))
            for t in (3, 5, 7, 11):
                u, v = -t*t % p, t
                for c in (1, 17, -23):
                    labels = (2*c*(u*X[:, :, 0]+v*X[:, :, 1])) % p
                    vals = f[labels]
                    direct = np.sum(vals[:, 0]*vals.prod(axis=1))*16/K**8
                    previous = line_data(p, K, c*u % p, c*v % p, f, B,
                                         (2, 0, 5), (2, 1, 7), False)[0]
                    self.assertAlmostEqual(direct, previous[2], places=13)

    def test_singleton_polynomials(self):
        p, K = 257, 4
        # At (1,2) the last two slopes collide since 10*6 = 15*4.
        bad = slots(p, K, [(1, 2)])
        self.assertTrue(any(len(set(map(tuple, row))) < 15 for row in bad))
        # At (1,1) the slopes 2,5,8 have no cross-form equality on this grid.
        X = slots(p, K, [(1, 1)])
        supports = []
        for row in X:
            labels = list(map(tuple, row))
            self.assertEqual(len(set(labels)), 15)
            supports.append(frozenset(labels[7:]))
        self.assertEqual(len(set(supports)), len(X))
        for i, t in enumerate(range(1, p)):
            if not allowed(p, K, -t*t % p, t):
                continue
            x = X[i]
            cells = (x[:, 1]*t-x[:, 0]*t*t) % p
            self.assertNotIn(0, cells)

    def test_tuple_fibres(self):
        p, K = 257, 4
        X = slots(p, K, sample(K)[0])
        t = 13
        self.assertTrue(allowed(p, K, -t*t % p, t))
        labels = (t*X[:, :, 1]-t*t*X[:, :, 0]) % p
        w = np.random.default_rng(2).normal(size=len(X))
        for ix in ((0,), (7, 11), (0, 7, 11), (0, 4, 10, 14)):
            _, inv = np.unique(labels[:, ix], axis=0, return_inverse=True)
            inv = inv.ravel()
            mass = np.bincount(inv, weights=w)
            direct = np.sum(np.outer(w, w)[inv[:, None] == inv[None, :]])
            self.assertAlmostEqual(mass @ mass, direct, places=9)

    def test_union(self):
        p = 257
        X = slots(p, 4, sample(4)[0])
        labels = (13*X[:, :, 1]-169*X[:, :, 0]) % p
        labels = labels[np.all(np.diff(np.sort(labels, axis=1), axis=1) != 0, axis=1)]
        labels = labels[::7][:137]
        mask = disjoint_mask(p, labels)
        direct = np.array([[set(x).isdisjoint(y) for y in labels] for x in labels])
        np.testing.assert_array_equal(mask, direct)
        # Repeated matches have to contribute just once.
        self.assertTrue(np.all(mask.diagonal() == 0))
        self.assertEqual(disjoint_mask(p, labels[:0]).shape, (0, 0))

    def test_ratio_masks(self):
        p = 257
        X = slots(p, 4, sample(4)[0])
        labels = (13*X[:, :, 1]-169*X[:, :, 0]) % p
        rows = labels[::19]
        for ratios in ((1, 2), (1, -1, 2, -2, 129, -129)):
            masked = disjoint_mask(p, rows, ratios)
            forbidden = [set((int(j)*r) % p for j in x for r in ratios) for x in rows]
            direct = np.array([[x.isdisjoint(y) for y in rows] for x in forbidden])
            np.testing.assert_array_equal(masked, direct)

    def test_cycle_directions(self):
        # The three forms s,t,r=(2m,5n,m+7n) are independent in pairs.
        p = 17
        forms = [(2*m % p, 5*n % p, (m+7*n) % p)
                 for m, n in [(1, n) for n in range(p)]+[(0, 1)]]
        for a in range(p):
            for b in range(p):
                for c in range(p):
                    if a or b or c:
                        hits = sum((a*t*r+b*s*r+c*s*t) % p == 0 for s, t, r in forms)
                        self.assertLessEqual(hits, 2)

    def test_slot_graph_exponents(self):
        # Every nonempty subset of the 15 positions, including parallel edges.
        R = [(0, 3), (0, 4), (1, 3), (1, 4)]
        Q = [(0, 3), (0, 5), (2, 3), (2, 5)]
        slots0 = [(x, y, j) for j, cells in enumerate([R+Q[1:], R, Q]) for x, y in cells]
        for mask in range(1, 1 << 15):
            edges = [edge for i, edge in enumerate(slots0) if (mask >> i) & 1]
            h = len({v for x, y, _ in edges for v in (x, y)})
            self.assertGreaterEqual(min(6, h+2), h)
            self.assertGreaterEqual(5*min(3, h-1), 3*(h-1))
            if len({j for _, _, j in edges}) == 1 and h == 2*len(edges):
                self.assertGreaterEqual(min(3, h-1), len(edges))
            else:
                self.assertGreaterEqual(5*min(4, h), 4*(h-1))

    def test_archives(self):
        with Path(__file__).with_name("cubic_lines.csv").open() as stream:
            rows = list(csv.DictReader(stream))
        with Path(__file__).with_name("denominator_twists.csv").open() as stream:
            prev = list(csv.DictReader(stream))
        self.assertEqual([int(row["K"]) for row in rows], [4, 5, 6])
        for row, old in zip(rows, prev):
            for key in ("fixed", "joint_mean"):
                self.assertAlmostEqual(float(row[key]), float(old[key]), places=14)
            self.assertAlmostEqual(float(row["cubic"]), float(row["joint_mean"])
                                   + float(row["signed_nontrivial"]), places=14)
            self.assertGreaterEqual(float(row["min_triangle"]), float(row["cubic"]))
        np.testing.assert_allclose(np.array(list(rows[0].values()), float),
                                   np.array(profile(4), float), atol=1e-14)
        with Path(__file__).with_name("cubic_collisions.csv").open() as stream:
            row = next(csv.DictReader(stream))
        self.assertAlmostEqual(float(row["any_cross_hit"])+float(row["no_cross_hit"]),
                               float(row["clean"]), places=14)
        np.testing.assert_allclose(np.array(list(row.values())[1:], float),
                                   collision_profile(), atol=1e-14)

    def test_direction_prescription(self):
        # For a fixed admissible grid, a cross-form equality fixes one projective direction.
        p, K, t = 257, 4, 13
        I = list(range(K, 2*K))
        for x, y, X in permutations(I, 3):
            a, b = (y-t*x) % p, (y-t*X) % p
            hits = [(m, n) for m, n in sample(K)[0] if (a*2*m-b*5*n) % p == 0]
            self.assertLessEqual(len(hits), 1)
        with self.assertRaises(ValueError):
            profile(3)


if __name__ == "__main__":
    unittest.main()
