"""Finite checks for the rectangle argument and CRT weights."""
from cmath import exp
from itertools import product
from math import gcd, pi, prod, sqrt
import unittest

import numpy as np

from kloosterman_boxes import fourth, profile, rectangle, sample, slopes, trace, units
from test_mixed import factors
from test_prime_steps import read


def kl(L, a, b):
    if L == 1:
        return 1
    return sum(exp(2j*pi*((a*v+b*pow(v, -1, L)) % L)/L)
               for v in units(L))/sqrt(L)


def components(y, d, b, j):
    """Split all repeated primes and primes of j off before using k,l."""
    L = y*d*b
    ps = factors(L)
    Y, D, B = (prod(p for p in factors(m) if ps.count(p) == 1 and j % p)
               for m in (y, d, b))
    return L//(Y*D*B), Y, D, B


class BoxTests(unittest.TestCase):
    def test_trace_and_rectangle(self):
        for q in (7, 11, 35, 77):
            f = trace(q)
            np.testing.assert_allclose(f, [kl(q, 1, x) for x in range(q)], atol=1e-12)
            for u, v in [(1, 1), (2, 3), (3, -2)]:
                t = np.arange(3, 7)
                matrix = f[(u*t[:, None]+v*t) % q]
                corners = sum(matrix[x, y]*matrix[X, y]*matrix[x, Y]*matrix[X, Y]
                              for x, X, y, Y in product(range(len(t)), repeat=4))
                self.assertAlmostEqual(rectangle(matrix), corners/len(t)**4)
                a = np.exp(2j*pi*t/5)
                b = np.exp(-2j*pi*t/7)
                self.assertLessEqual(abs(a @ matrix @ b/len(t)**2)**4,
                                     rectangle(matrix)+1e-12)

    def test_complete_fourth_moment_identity(self):
        # For F_3 we can enumerate all four independent rectangles by
        # grouping them in pairs. Check sum C^4 via a Gram matrix.
        q = 3
        f = trace(q)
        slopes_all = list(product(units(q), repeat=2))
        rects = list(product(range(q), repeat=4))
        rows = np.array([[prod(f[(u*i+v*j) % q] for i in (x, X) for j in (y, Y))
                          for u, v in slopes_all] for x, X, y, Y in rects])
        pairs = (rows[:, None, :]*rows[None, :, :]).reshape(-1, len(slopes_all))
        moment = sum(np.sum((block @ pairs.T)**4)
                     for block in np.array_split(pairs, 40))/len(pairs)**2
        expected = 0.
        for idx in product(range(len(slopes_all)), repeat=4):
            one = np.prod(rows[:, idx], axis=1).mean()
            expected += one**4
        self.assertAlmostEqual(moment/expected, 1., places=10)

    def test_affine_exceptions(self):
        # An odd pair survives in the affine tuple away from the listed lines.
        q = 5
        for seq in product([(1, 1), (1, 2), (2, 2), (2, 1)], repeat=4):
            if all(seq.count(a) % 2 == 0 for a in seq):
                continue
            for y, Y in product(units(q), repeat=2):
                if any((v*y-V*Y) % q == 0 for u, v in seq for U, V in seq if u == U):
                    continue
                forms = [(u, v*j % q) for u, v in seq for j in (y, Y)]
                self.assertTrue(any(forms.count(a) % 2 for a in forms))

    def test_squarefree_product(self):
        q = 35
        f = trace(q)
        count = 0.
        for u, v in product(units(q), repeat=2):
            for k, l in product((2, 3), repeat=2):
                x = u*k+v*l
                value = prod(kl(p, 1, x*pow(q//p, -2, p)) for p in (5, 7))
                self.assertAlmostEqual(abs(value-f[x % q]), 0., places=10)
            count += rectangle(np.array([[f[(u*k+v*l) % q] for l in (2, 3)]
                                        for k in (2, 3)]))**4
        self.assertAlmostEqual(fourth(q, 2, block=7)/count, 1., places=12)

    def test_local_weights(self):
        M, h = 6, 2
        # L0 may meet y or either denominator and can share primes with j.
        for y, d, b, j in [(5, 7, 11, 1), (25, 7, 11, -2), (5, 7, 11, 7),
                            (35, 7, 11, 3), (35, 55, 13, 5), (11, 5, 35, -7)]:
            L = y*d*b
            small, Y, D, B = components(y, d, b, j)
            self.assertEqual(L, small*Y*D*B)
            root = prod(p**(factors(L).count(p)//2) for p in set(factors(L)))
            self.assertLessEqual(small, root**3*gcd(j, L))
            for k, l in [(2, 3), (5, 1), (d, b)]:
                n = k*b-l*d
                value = kl(L, j, -h*n*pow(M, -1, L))
                combined = 1
                if Y > 1:
                    u, v = slopes(Y, d, b, j, y//Y, M, h)
                    combined *= kl(Y, 1, u*k+v*l)
                for q, x in [(D, k*b), (B, -l*d)]:
                    if q > 1:
                        inv = pow(L//q, -1, q)
                        combined *= kl(q, j*inv, -h*x*inv*pow(M, -1, q))
                if small > 1:
                    inv = pow(L//small, -1, small)
                    w = -h*inv*pow(M, -1, small)
                    combined *= sum(exp(2j*pi*j*inv*t/small)
                                    * exp(2j*pi*((w*k*b*pow(t, -1, small)) % small)/small)
                                    * exp(-2j*pi*((w*l*d*pow(t, -1, small)) % small)/small)
                                    for t in units(small))/sqrt(small)
                self.assertAlmostEqual(abs(value-combined), 0., places=9)

    def test_collisions(self):
        # Include non-coprime d,d' in a wider sample than the archive.
        q = 83
        seen = {}
        repeats = 0
        for d, b, j in product(range(10, 19), range(10, 19), range(1, 13)):
            pair = slopes(q, d, b, j)
            a, c, t = seen.setdefault(pair, (d, b, j))
            if (a, c, t) != (d, b, j):
                repeats += 1
            self.assertEqual((a*b-c*d) % q, 0)
            if (a, c) == (d, b):
                self.assertEqual(t, j)
        self.assertGreater(repeats, 0)

    def test_large_gcd_tail(self):
        for d, b, k, l in product(range(3, 10), range(3, 10), range(1, 5), range(1, 5)):
            n = k*b-l*d
            self.assertEqual(gcd(n, d), gcd(k*b, d))
            self.assertEqual(gcd(n, b), gcd(l*d, b))
            for y in (5, 6, 9):
                L = y*d*b
                self.assertLessEqual(4*gcd(n, L), gcd(n, y)*(gcd(n, d)+gcd(n, b))**2)
                if n:
                    V, Z = 40, 4
                    mass = sum(sqrt(gcd(j, n, L)) for j in range(1, V+1)
                               if gcd(j, L) > Z)
                    ps = factors(L)
                    tau = prod(1+ps.count(p) for p in set(ps))
                    self.assertLessEqual(mass, V*tau*sqrt(gcd(n, L))/Z)

    def test_archive(self):
        rows = read("kloosterman_boxes")
        self.assertEqual(len(rows), 8)
        for row in rows:
            K, q = int(row["K"]), int(row["q"])
            self.assertEqual(len(set(factors(q))), len(factors(q)))
            counts = sample(q, K)
            self.assertEqual(sum(counts.values()), int(row["triples"]))
            self.assertEqual(len(counts), int(row["distinct"]))
            self.assertEqual(max(counts.values()), int(row["max_multiplicity"]))
            if K <= 4:
                np.testing.assert_allclose(list(map(float, row.values())),
                                           list(map(float, profile(q, K))), atol=1e-9)
