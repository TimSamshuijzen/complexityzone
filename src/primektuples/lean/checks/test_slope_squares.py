"""Independent checks for the slope extension and coordinate separation."""
import csv
from itertools import product
from math import comb, perm
from pathlib import Path
import unittest

import numpy as np

from coordinate_patterns import classify, counts, matchings
from crossing_cells import weights
from private_row import contract
from separate_axes import calculate as separated, layout, unrestricted
from slope_squares import calculate as slopes_calculate, square
from test_anchor_pin import example
from test_private_row import direct


def read(name):
    with Path(__file__).with_name(name+".csv").open(newline="") as src:
        return list(csv.DictReader(src))


class SlopeSquareTests(unittest.TestCase):
    def test_expanded_square(self):
        K, p, labels, forms, scale, f = example()
        slopes = np.unique(forms)
        got = square(K, p, labels, slopes, scale, f)
        for l, gamma in enumerate(scale):
            m = np.array([f[gamma*a*labels % p].reshape(K, K) for a in slopes])
            trace = 0.
            for a, b in product(m, repeat=2):
                g = (a*b) @ (a*b).T/K
                trace += np.trace(g @ g)/K**5
            self.assertAlmostEqual(got[l, :2].sum(), trace)
            expected = np.zeros(3)
            for x, u, y, v in product(range(K), repeat=4):
                h = m[:, x, y]*m[:, x, v]*m[:, u, y]*m[:, u, v]
                if x != u and y != v:
                    expected[1] += h.sum()**2
                    expected[2] += h @ h
                else:
                    expected[0] += h.sum()**2
            np.testing.assert_allclose(got[l], expected/K**7, atol=1e-14)

    def test_singleton(self):
        # Distinct slopes on a positive row pair never give the same scaled set.
        K, p = 5, 631
        for x in range(K, 2*K):
            for u in range(x+1, 2*K):
                pairs = {frozenset((a*x % p, a*u % p)) for a in range(1, p)}
                self.assertEqual(len(pairs), p-1)

    def test_slope_archive(self):
        data = read("slope_squares")
        self.assertEqual([int(r["K"]) for r in data], list(range(5, 11)))
        for r, old in zip(data, read("anchor_pin_cycles")):
            for field in ("K", "p", "vectors", "A", "AB"):
                self.assertAlmostEqual(float(r[field]), float(old[field]), places=11)
            self.assertTrue(0 <= float(r["max_fraction"]) <= 1+1e-12)
            self.assertLessEqual(float(r["RB"]), 2*float(r["WB"])+1e-13)
            if int(r["K"]) == 5:
                count, n, got = slopes_calculate(5, int(r["p"]))
                self.assertEqual((count, n), (7, 11))
                np.testing.assert_allclose(got, np.array(list(r.values())[4:], float), atol=1e-13)

    def test_patterns(self):
        pats = list(matchings())
        self.assertEqual(len(set(pats)), 34)
        K = 7
        # A fixed first triple leaves K-3 labels for the unmatched second positions.
        self.assertEqual(sum(perm(K-3, 3-len(r)) for r in pats), perm(K, 3))
        self.assertEqual(counts(), {"common anchor line": 427, "corner on side": 16,
                                     "double and single": 8, "double edge": 4,
                                     "four-cycle": 2, "one pin": 8,
                                     "one private match": 8, "prescriptions": 624,
                                     "separated": 1, "strip and edge": 32,
                                     "three-edge path": 8, "two double edges": 2,
                                     "two edges": 8, "two-edge path": 8})
        for r, c in product(pats, repeat=2):
            self.assertEqual(classify(r, c), classify(c, r))
            self.assertEqual(classify(r, c), classify(tuple((y, x) for x, y in r),
                                                       tuple((y, x) for x, y in c)))

    def test_selected_slot_degrees(self):
        # The seven s cells and the four cells for each of t and r.
        slots = [(0, 0), (0, 1), (1, 0), (1, 1), (0, 2), (2, 0), (2, 2)]
        slots += [(0, 0), (0, 1), (1, 0), (1, 1), (0, 0), (0, 2), (2, 0), (2, 2)]
        masks = [(1 << x) | (1 << (3+y)) for x, y in slots]
        # Determine the minimum slot cover from scratch for each of the 32767 lists.
        # Removing one slot already gives the cover for a redundant position pair.
        span, size = [0], [0]
        worst = {}
        for subset in range(1, 1 << len(slots)):
            bit = subset & -subset
            used = span[subset-bit] | masks[bit.bit_length()-1]
            span.append(used)
            r = subset.bit_count()
            bits = subset
            while bits:
                bit = bits & -bits
                if span[subset-bit] == used:
                    r = min(r, size[subset-bit])
                bits -= bit
            size.append(r)
            e = (used & 0b001001).bit_count()
            h = used.bit_count()-e
            worst[h, e] = max(worst.get((h, e), 0), r)
        for (h, e), r in worst.items():
            self.assertLessEqual(r, h+e-1)
            if not e:
                self.assertIn(h, (2, 4))
                self.assertLessEqual(r, h//2)
            # Check both endpoints of the linear bound for H = K^a, 0 <= a <= 1/2.
            for a in (0, .5):
                self.assertLessEqual(-1-e+max(0, 2-h)+a*r, -1+2*a)

    def test_matrix_paths(self):
        rng = np.random.default_rng(59)
        K = 5
        a, b, c, d = rng.normal(size=(4, K, K))
        p, q = c.sum(axis=1)/K, d.sum(axis=0)/K
        two = sum(p[x]*a[x, y]*q[y] for x, y in product(range(K), repeat=2))/K
        three = sum(p[x]*a[x, y]*b[u, y]*p[u]
                    for x, u, y in product(range(K), repeat=3))/K**2
        four = sum(a[x, y]*b[u, y]*c[u, v]*d[x, v]
                   for x, u, y, v in product(range(K), repeat=4))/K**4
        self.assertAlmostEqual(two, p @ a @ q/K)
        self.assertAlmostEqual(three, p @ a @ b.T @ p/K**2)
        self.assertAlmostEqual(four, np.trace(a @ b.T @ c @ d.T)/K**4)

    def test_separated_sum(self):
        K, p, labels, forms, scale, f = example()
        cells, private, corners, edges, index, _ = layout(K)
        mass = np.array([.3, .7])
        val = weights(K, p, labels, forms, scale, f, cells, private, corners, np.arange(2), 2)
        test = np.random.default_rng(54).normal(size=(2, K*K, 2, K*K))
        test += test.transpose(2, 3, 0, 1).copy()
        got = contract(K, val, mass, test, edges[:2], index[:2])[:, 0]
        all_got = unrestricted(val, mass, test, edges[:2])
        want = np.zeros((2, 3))
        total = np.zeros(3)
        for z, w in edges[:2]:
            for l, gamma in enumerate(scale):
                for a, b in product(range(2), repeat=2):
                    A = direct(K, p, labels, forms[a], gamma, f, z)
                    B = direct(K, p, labels, forms[b], gamma, f, w)
                    k = sum(int(abs(sum(h.values())) > K**(1/18)) for h in (A, B))
                    factor = 2*mass[l]*test[a, z, b, w]
                    total[k] += factor*sum(A.values())*sum(B.values())
                    for ((r, c), u), ((s, d), v) in product(A.items(), B.items()):
                        if not r & s and not c & d:
                            want[l, k] += factor*u*v
        np.testing.assert_allclose(all_got, total, atol=1e-12)
        np.testing.assert_allclose(got[:, 0], want.sum(axis=0), atol=1e-12)
        np.testing.assert_allclose(got[:, 1], abs(want).sum(axis=0), atol=1e-12)

    def test_coordinate_archive(self):
        archive = read("separate_axes")
        self.assertEqual([(int(r["K"]), int(r["large_count"])) for r in archive],
                         list(product((6, 7), range(3))))
        for r in archive:
            K = int(r["K"])
            self.assertEqual(int(r["patterns"]), (comb(K-2, 2)*comb(K-4, 2))**2)
            self.assertAlmostEqual(float(r["total_x256"]),
                                   float(r["overlap_x256"])+float(r["separate_x256"]), places=19)
            self.assertLessEqual(abs(float(r["separate_x256"])), float(r["abs_sample_separate_x256"]))
            if K == 6:
                old = sum(float(a["total_x256"]) for a in read("crossing_cells")
                          if a["K"] == "6" and a["large_count"] == r["large_count"])
                self.assertAlmostEqual(float(r["total_x256"]), old, places=18)
        _, _, _, got = separated(6, 1297)
        expected = np.array([list(r.values())[6:] for r in archive[:3]], float)
        np.testing.assert_allclose(got, expected, atol=1e-18)


if __name__ == "__main__":
    unittest.main()
