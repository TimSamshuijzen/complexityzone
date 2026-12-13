"""Exact checks for the cyclotomic specializations."""
import csv
from itertools import product
from pathlib import Path
import unittest

import numpy as np

from constant_degrees import (certify, field_radial, irreducible, place, prime,
                              raw_trace, solve, three_polynomials)
from fixed_triangles import sample
from gap_averages import directions
from rectangle_overlaps import pairs


class ConstantDegreeTests(unittest.TestCase):
    def test_literal_sum(self):
        K, p = 4, 257
        B = sample(K)[0]
        ell, root = place(p)
        self.assertTrue(prime(ell))
        self.assertNotEqual(root, 1)
        self.assertEqual(pow(root, p, ell), 1)
        f = raw_trace(p, ell, root)
        # Second Kloosterman parametrization with the two factors reversed.
        for t in range(p):
            x = sum(pow(root, (pow(j, -1, p)+j*t) % p, ell) for j in range(1, p))
            self.assertEqual(int(f[t]), x % ell)
        u, v, _ = next(directions(p, K))
        D = np.array([1, 16, 25])
        actual = field_radial(p, K, u, v, f, B, D, ell)
        rects = [set(product(a, b)) for a, b in product(pairs(K)+K, repeat=2)]
        H = []
        for j in range(p):
            row = []
            for R in rects:
                value = pow(p, -2, ell)
                for x, y in R:
                    value = value*int(f[2*j*(u*x+v*y) % p]) % ell
                row.append(value)
            H.append(row)
        links = [(i, j) for i, R in enumerate(rects)
                 for j, S in enumerate(rects) if len(R & S) == 1]
        for k, rho in enumerate(D.tolist()):
            for idx, (m, n) in enumerate(B):
                s, t, r = (2*rho*m) % p, (5*rho*n) % p, (rho*(m+7*n)) % p
                def kernel(a):
                    if a in (s, 0) or t in (s, 0):
                        return 0
                    return sum(H[s][i]*H[t][i]*H[s][j]*H[a][j] for i, j in links) % ell
                total = kernel(r)-sum(map(kernel, range(p)))*pow(p, -1, ell)
                self.assertEqual(int(actual[k, idx]), total*16*pow(K, -8, ell) % ell)

    def test_irreducible(self):
        # A quadratic or cubic over a field is irreducible iff it has no root.
        for ell in (2, 3, 5):
            for d in (2, 3):
                for a in product(range(ell), repeat=d):
                    P = (1, *a)
                    direct = all(sum(c*x**i for i, c in enumerate(P[::-1])) % ell
                                 for x in range(ell))
                    self.assertEqual(irreducible(P, ell), direct)
        with self.assertRaises(ValueError):
            irreducible((1, 0, 0, 0, 1), 5)
        with self.assertRaises(ArithmeticError):
            solve(np.zeros((3, 3), dtype=int), np.ones(3, dtype=int), 7)

    def test_spectral_interpolation(self):
        ell = 1009
        # The rational orthogonal block has first column (3,4,0)/5.
        V = np.array([[3, -4, 0], [4, 3, 0], [0, 0, 5]])*pow(5, -1, ell) % ell
        g = np.array([4, 11, 6])
        G = (V*g) @ V.T % ell
        expected = [g, V.sum(axis=0)**2*pow(3, -1, ell) % ell,
                    V.sum(axis=0)**2*g % ell]
        for poly, roots in zip(three_polynomials(G, ell), expected):
            literal = np.array([1])
            for root in roots:
                literal = np.convolve(literal, [1, -int(root)]) % ell
            np.testing.assert_array_equal(np.array(poly), literal)

    def test_archive(self):
        with Path(__file__).with_name("constant_degrees.csv").open() as f:
            data = [list(map(int, row)) for row in list(csv.reader(f))[1:]]
        self.assertEqual([row[0] for row in data], [4, 5, 6])
        for row in data:
            self.assertEqual(certify(row[0]), row)
        with self.assertRaises(ValueError):
            certify(7)


if __name__ == "__main__":
    unittest.main()
