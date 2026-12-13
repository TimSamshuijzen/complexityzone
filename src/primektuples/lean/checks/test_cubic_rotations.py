"""Direct all-slot comparison, orbit arithmetic and degree bounds."""
import csv
from fractions import Fraction as Q
import io
from itertools import permutations, product
from math import isqrt
from pathlib import Path
import unittest

import numpy as np

from common_heights import heights
from cubic_rotations import contract, shapes
from partial_triples import masks
import rotation_denominators as denominators
from rotation_scores import contrasts, output, read
from scalar_ratios import powers
from separate_axes import layout
from test_anchor_pin import example


def ordered(K, p, labels, forms, scale, f, z):
    """Direct ordered rectangles with a set of input residues, before dividing by K²."""
    x, y = divmod(z, K)
    for (a, b), (u, v) in product(permutations(set(range(K))-{x}, 2),
                                  permutations(set(range(K))-{y}, 2)):
        R, S = {z, x*K+u, a*K+y, a*K+u}, {z, x*K+v, b*K+y, b*K+v}
        slots = [j*labels[i] % p for j, cells in zip(forms, (R | S, R, S)) for i in cells]
        if len(set(slots)) != 15:
            continue
        vals = f[(np.array(slots)[:, None]*scale) % p].prod(axis=0)
        vals *= f[forms[0]*labels[z]*scale % p]
        yield {x, a, b}, {y, u, v}, set(slots), vals


class CubicRotationTests(unittest.TestCase):
    def test_literal_cross_check(self):
        K, p, labels, forms, scale, f = example()
        g = powers(p)
        log = np.full(p, -1, dtype=int)
        log[g] = np.arange(p-1) % (p//2)
        cells, _, corners, edges, index, _ = layout(K)
        mass = np.array([.3, .7])
        # Include distinct vectors sharing a first scalar, as well as a different first scalar.
        forms = np.vstack((forms, [4, 5, 9]))
        sc, group = np.unique(forms[:, 0], return_inverse=True)
        group = group.ravel()
        data = shapes(K, p, labels, forms, scale, f, cells, corners, group, len(sc))
        logs = log[sc[:, None]*labels % p]
        _, _, _, aligned, idx, _ = layout(K, parallel=True)
        take = [0, 37, 214, len(edges), len(edges)+len(aligned)-1]
        edges = np.concatenate((edges, aligned))
        index = np.concatenate((index, idx))
        got = contract(p, edges[take], index[take], logs, group, mass, *data)
        direct = np.zeros_like(got)
        rejected = 0
        for z, w in edges[take]:
            left = [list(ordered(K, p, labels, b, scale, f, z)) for b in forms]
            right = [list(ordered(K, p, labels, b, scale, f, w)) for b in forms]
            for a, b in product(range(len(forms)), repeat=2):
                den, num = int(forms[a, 0]*labels[z]), int(forms[b, 0]*labels[w])
                k = log[num*pow(den, -1, p) % p]
                for (r, c, s, u), (q, d, t, v) in product(left[a], right[b]):
                    if r & q or c & d:
                        continue
                    val = (mass @ (u*v))/K**4
                    for j in (k, -k):
                        direct[0, j] += val
                        if not s & t:
                            direct[1, j] += val
                    rejected += bool(s & t)
        self.assertGreater(rejected, 0)
        np.testing.assert_allclose(got, direct, atol=1e-12)

    def test_archive(self):
        band, data = read()
        p, K = 1297, 6
        g = powers(p)
        h = heights(p)[g[:p//2]]
        np.testing.assert_array_equal(band.ravel(), (K < h) & (h <= isqrt(p)//2))
        test, occ = masks(K, p, g)
        np.testing.assert_array_equal(occ, np.tile(band.sum(axis=0), 3))
        with Path(__file__).with_name("separate_axes.csv").open(newline="") as src:
            reference = sum(float(r["separate_x256"]) for r in csv.DictReader(src) if r["K"] == "6")
        self.assertAlmostEqual(reference, data["axes"].ravel() @ test/3, places=19)
        for mass in data.values():
            np.testing.assert_allclose(mass.ravel(), mass.ravel()[(-np.arange(p//2)) % (p//2)])
            s, v = contrasts(band, mass)
            self.assertAlmostEqual(s.sum(), mass.ravel() @ test/3, places=19)
            for i, t in enumerate(band.T):
                a = mass[:, i]
                self.assertAlmostEqual(3*v[i], sum((a[j]-a[j-1])**2 for j in range(3)), places=28)
                if t.sum() in (1, 2):
                    j = int(np.where(t != (t.sum()-1))[0][0])
                    expected = (1-2*t[j])*(2*a[j]-a[j-1]-a[j-2])/3
                    self.assertAlmostEqual(s[i], expected, places=21)
        out = io.StringIO()
        output(csv.writer(out, lineterminator="\n"))
        self.assertEqual(out.getvalue(), Path(__file__).with_name("rotation_scores.csv").read_text())

    def test_denominators(self):
        band, data = read()
        parts = denominators.bins(6, 1297, band, data["distinct"])
        score, _ = contrasts(band, data["distinct"])
        for j in (1, 2):
            keep = band.sum(axis=0) == j
            self.assertEqual(parts[:, j-1, 0].sum(), j*keep.sum())
            self.assertAlmostEqual(parts[:, j-1, 1].sum(), score[keep].sum(), places=20)
        out = io.StringIO()
        denominators.output(csv.writer(out, lineterminator="\n"))
        archive = Path(__file__).with_name("rotation_denominators.csv").read_text()
        self.assertEqual(out.getvalue(), archive)
        self.assertEqual(-Q(5, 21)+Q(6, 7)*Q(26, 100), -Q(8, 525))

    def test_two_degree_bounds(self):
        rng = np.random.default_rng(216)
        for n in (10, 20, 40):
            w = rng.uniform(size=(n, n)) > .7
            a, b = rng.normal(size=(2, n))
            d, e = w.sum(axis=1).max(), w.sum(axis=0).max()
            self.assertLessEqual((a @ w @ b)**2, d*e*(a @ a)*(b @ b))
        # Maximal exponents for the two branches occur at their endpoints.
        for m in (Q(0), Q(4, 3), Q(976, 315), Q(4)):
            v = max(11+m, 10+7*m/4)
            high = 3*v/7-Q(122, 21)
            mixed = -Q(385, 72)+v/6+(2+m)/2+(3+m)/6
            bound = min(Q(4, 5), max(high, mixed, m-Q(31, 12)))
            self.assertLessEqual(bound, high)
            self.assertLessEqual(2*bound-m, -Q(472, 315))
        for m in (Q(0), Q(2), Q(41, 18)):
            v = max(11+m, 9+2*m)
            high = 3*v/7-Q(122, 21)
            self.assertLessEqual(-Q(277, 72)+v/6+2*m/3, high)
        self.assertEqual(4*Q(41, 36)+9, Q(122, 9))
        self.assertEqual(3*(9+4*Q(113, 100))/7-Q(122, 21), -Q(8, 525))


if __name__ == "__main__":
    unittest.main()
