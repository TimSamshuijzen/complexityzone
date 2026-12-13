"""Independent checks for the single-anchor distribution and signed split."""
import csv
from pathlib import Path
import unittest

import numpy as np

from anchor_tails import NAMES, calculate, components, summarize
from denominator_twists import allowed
from direction_moment import active_forms
from kloosterman_boxes import trace
from mobius_squares import geometry, rectangle_bins


def direct(K, p, labels, forms, scale, f, z):
    """Use sets of input values. No integer masks or row/column exclusion formula."""
    x, y = divmod(z, K)
    rows = [i for i in range(K) if i != x]
    cols = [j for j in range(K) if j != y]
    ids = scale*forms[:, None]*labels % p
    common = f[ids[0, z]]**2 * f[ids[1, z]] * f[ids[2, z]]
    rects = []
    means, maxima, averages, diag, sides = [], [], [], [], []
    for j in (1, 2):
        corners = {}
        values = np.zeros((K-1, K-1))
        for i, X in enumerate(rows):
            for k, Y in enumerate(cols):
                private = [x*K+Y, X*K+y, X*K+Y]
                slots = ids[[0, j]][:, [z]+private]
                if len(set(slots.flat)) == 8:
                    values[i, k] = np.prod(f[slots[:, 1:]])
                    corners[X, Y] = (set(slots.flat), values[i, k])
        rects.append(corners)
        means.append(values.sum()/K)
        energies = np.array([(values.sum(axis=0)**2).sum(), (values.sum(axis=1)**2).sum(),
                             (values**2).sum()])/K**2
        maxima.append(energies.max())
        averages.append(energies.mean())
        diag.append(energies[2])
        edges = [x*K+k for k in cols]+[k*K+y for k in rows]
        products = f[ids[0, edges]]*f[ids[j, edges]]
        sides.append(1+np.sum(products**2-1)/K)
    exact = overlap = cross = 0.
    for (a, b), (u, t) in rects[0].items():
        for (c, d), (v, r) in rects[1].items():
            if a == c or b == d:
                overlap += t*r
            elif len(u | v) != 15:
                cross += t*r
            else:
                exact += t*r*common
    return [exact/K**2, common, *means, *maxima, overlap/K**2, cross/K**2, *averages,
            *diag, *sides]


def archive(name, K):
    with Path(__file__).with_name(f"anchor_tails_{name}.csv").open(newline="") as src:
        return [r for r in csv.DictReader(src) if int(r["K"]) == K]


class AnchorTailTests(unittest.TestCase):
    def test_components(self):
        K, p = 5, 631
        forms = active_forms(K, p)
        scale = np.array([3, p-7])
        f = trace(p)
        grid = geometry(K)
        x, y = np.indices((K, K)).reshape(2, -1)+K
        directions = [t for t in range(1, p) if allowed(p, K, -t*t % p, t)]
        cross = 0
        for t in directions[::130]:
            labels = (t*y-t*t*x) % p
            parts = components(K, p, labels, forms, scale, f, *grid)
            orig = rectangle_bins(K, p, labels, forms, scale, np.zeros(p, dtype=int),
                                  f, *grid, True)
            np.testing.assert_allclose(parts[:, :, 0], orig/K**2, atol=1e-12)
            for i, b in enumerate(forms):
                for z in [0, 7, 12, 24]:
                    expected = direct(K, p, labels, b, scale[0], f, z)
                    cross += abs(expected[7])
                    np.testing.assert_allclose(parts[0, i*K*K+z], expected, atol=1e-12)
        self.assertGreater(cross, 0.)

    def test_boundary_and_zero(self):
        K = 5
        a = np.zeros((1, 25, 14))
        a[0, :5, 0] = [1., -2., 4., 64., -65.]
        a[0, :5, 4:6] = 1.
        a[0, :3, 2:4] = 2.
        stats, bins = summarize(K, a, np.array([1.]), np.array([0]), 1)
        np.testing.assert_allclose(stats[:, 0]*25, [21, 2, 2, 21, 1, 1, 0, 0, 0, 1, 1])
        np.testing.assert_allclose(bins.sum(axis=0), a[:, :, 0])

    def test_distribution_and_signed_totals(self):
        old = np.loadtxt(Path(__file__).with_name("partial_triples_by_det.csv"),
                         delimiter=",", skiprows=1)
        for K in (5, 6, 8):
            rows = archive("distribution", K)
            self.assertEqual([r["category"] for r in rows], NAMES)
            stats = np.array([list(r.values())[5:] for r in rows], dtype=float)
            np.testing.assert_allclose(stats[:3].sum(axis=0), stats[3:].sum(axis=0))
            self.assertAlmostEqual(stats[:3, 0].sum(), 1.)
            self.assertEqual(stats[1, 5], 0.)
            self.assertEqual(stats[2, 5], stats[2, 0])
            self.assertTrue(np.all(stats[:, 3:4] <= stats[:, :1]))
            for start in [12, 17]:
                x, y, xx, yy, xy = stats[:3, start:start+5].sum(axis=0)
                cov = xy-x*y
                self.assertGreater(cov, 0)
                self.assertLess(cov**2, (xx-x*x)*(yy-y*y))
            self.assertTrue(np.all(stats[:, -2:] >= 0.))
            pairs = archive("pairs", K)
            self.assertEqual([(r["first"], r["second"]) for r in pairs],
                             [(x, y) for x in NAMES[:3] for y in NAMES[:3]])
            mat = np.array([r["signed_x256"] for r in pairs], float).reshape(3, 3)
            np.testing.assert_allclose(mat, mat.T, atol=1e-16)
            target = old[(old[:, 0] == K) & (old[:, 3] != 0), 6].sum()
            np.testing.assert_allclose(mat.sum(), target, atol=1e-16)
            if K == 5:
                vectors, new, pair, count = calculate(K, 631, workers=1)
                self.assertEqual(vectors, int(rows[0]["vectors"]))
                self.assertEqual(count, int(rows[0]["evaluations"]))
                np.testing.assert_allclose(new, stats, atol=1e-13)
                np.testing.assert_allclose(pair, mat, atol=1e-16)


if __name__ == "__main__":
    unittest.main()
