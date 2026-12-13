"""Finite checks for the second moment of distinct rectangles."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product, combinations
from math import gcd, prod
import unittest

import numpy as np

from distinct_rectangles import moments, profile
from kloosterman_boxes import trace, units
from test_prime_steps import read


def corners(xs, ys):
    return [(x, y) for i in (0, 2) for x in xs[i:i+2] for y in ys[i:i+2]]


def complete(p, xs, ys):
    u = np.asarray(units(p))
    f = trace(p)
    return np.sum(prod(f[(x*u[:, None]+y*u) % p] for x, y in corners(xs, ys)))


def loss(h, r, a, k):
    return (16*k+4*(a+r)-8*h + max(0, r-3*a) - min(a+r-h, r-a)
            + max(Q(11, 48)*(r-a), r-a-Q(37, 12)*k))


class DistinctTests(unittest.TestCase):
    def test_expanded_second(self):
        for p, K in [(5, 3), (7, 3), (15, 2)]:
            pairs = [(x, y) for x, y in product(range(K, 2*K), repeat=2) if x != y]
            rows = [a+b for a, b in product(pairs, repeat=2)]
            expanded = sum(complete(p, x, y) for x, y in product(rows, repeat=2))
            self.assertAlmostEqual(moments(p, K, block=5)[2], expanded/K**8, places=10)

    def test_factorization_and_scaling(self):
        for xs, ys in [((1, 2, 3, 5), (2, 3, 4, 5)), ((1, 6, 8, 3), (3, 1, 9, 2)),
                       ((2, 4, 4, 2), (1, 6, 6, 1))]:
            value = complete(35, xs, ys)
            self.assertAlmostEqual(value, complete(5, xs, ys)*complete(7, xs, ys), places=8)
            self.assertAlmostEqual(value, complete(35, [2*x for x in xs], [3*y for y in ys]),
                                   places=8)

    def test_even_patterns(self):
        # Include zero coordinates and both internal degeneracies.
        p = 3
        tuples = list(product(range(p), repeat=4))
        for xs, ys in product(tuples, repeat=2):
            even = all(n % 2 == 0 for n in Counter(corners(xs, ys)).values())
            collapsed = all(xs[i] == xs[i+1] or ys[i] == ys[i+1] for i in (0, 2))
            match = set(xs[:2]) == set(xs[2:]) and set(ys[:2]) == set(ys[2:])
            self.assertEqual(even, collapsed or match)

    def test_sliced_moment(self):
        p = 5
        yy = (1, 2, 1, 4)
        lhs = sum(complete(p, xs, yy)**2 for xs in product(range(p), repeat=4))/p**4
        f = trace(p)
        rhs = 0.
        for u, v, a, b in product(units(p), repeat=4):
            value = 1.
            for i in (0, 2):
                y, z = yy[i:i+2]
                forms = [(u, v*y % p), (u, v*z % p), (a, b*y % p), (a, b*z % p)]
                if all(n % 2 == 0 for n in Counter(forms).values()):
                    self.assertEqual(u, a)
                    self.assertIn(v*y % p, (b*y % p, b*z % p))
                value *= (sum(prod(f[(s*x+t) % p] for s, t in forms)
                              for x in range(p))/p)**2
            rhs += value
        self.assertAlmostEqual(lhs, rhs, places=8)

    def test_plane_and_line_cuts(self):
        # Two primitive annihilators obtained from reduced dot-product collisions.
        for x in product(range(2, 7), repeat=4):
            values = {}
            a = None
            for b in product(range(4), repeat=4):
                t = sum(v*w for v, w in zip(b, x))
                if t in values:
                    a = [v-w for v, w in zip(b, values[t])]
                    break
                values[t] = b
            self.assertIsNotNone(a)
            a = [i//gcd(*a) for i in a]
            self.assertTrue(any(a))
            self.assertEqual(sum(v*w for v, w in zip(a, x)), 0)
            pivot = max(range(4), key=lambda i: abs(a[i]))
            limits = [7]*4
            limits[pivot] = abs(a[pivot])
            values = {}
            for b in product(*(range(v) for v in limits)):
                t = sum(v*w for v, w in zip(b, x))
                if t in values:
                    b = [v-w for v, w in zip(b, values[t])]
                    break
                values[t] = b
            self.assertLess(abs(b[pivot]), abs(a[pivot]))
            self.assertTrue(any(a[i]*b[j] != a[j]*b[i] for i, j in combinations(range(4), 2)))
            self.assertEqual(sum(v*w for v, w in zip(b, x)), 0)

    def test_projective_determinants(self):
        # A projective pair can vanish at one prime. Its determinant still vanishes.
        for m in (5, 35, 77):
            bins = {}
            for x, y in product(range(1, 32), repeat=2):
                if gcd(x, y) != 1:
                    continue
                signature = tuple(x*pow(y, -1, p) % p if y % p else None
                                  for p in (5, 7, 11) if m % p == 0)
                bins.setdefault(signature, []).append((x, y))
            for pairs in bins.values():
                for (a, b), (c, d) in combinations(pairs, 2):
                    self.assertEqual((a*d-b*c) % m, 0)
                    self.assertGreaterEqual(abs(a*d-b*c), m)

    def test_exponents(self):
        for t in (Q(373, 3921), Q(613, 8913)):
            h = (4-2*t)/7
            r = 1+t-h
            a = h-r+2*t if t == Q(373, 3921) else t+h/2
            self.assertEqual(loss(h, r, a, t), 0)
            self.assertLess(loss(h, r, a, t-Q(1, 100000)), 0)
        b = Q(1034, 1887)
        self.assertEqual(loss(b, b, 4*b-2, 2*b-1), 0)
        self.assertEqual(Q(1, 2)*Q(11, 3)+Q(5, 4), 4*Q(37, 48))
        # The former fixed cutoff allows an unsuccessful inner scale.
        t = Q(951, 10000)
        h = (4-2*t)/7
        r = 1+t-h
        self.assertGreater(loss(h, r, 2*h-r-4*t, t), 0)
        self.assertLess(loss(h, r, r-t-h/2, t), 0)

    def test_archive(self):
        rows = read("distinct_rectangles")
        self.assertEqual(len(rows), 8)
        for row in rows:
            K, q = int(row["K"]), int(row["q"])
            self.assertLessEqual(float(row["selected_abs"]), float(row["cauchy_bound"]))
            if K <= 4:
                np.testing.assert_allclose(list(map(float, row.values())),
                                           list(map(float, profile(q, K))), atol=1e-10)
