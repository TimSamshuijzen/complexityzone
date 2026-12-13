"""Checks using the original selected frequencies, before reciprocity."""
from cmath import exp
from fractions import Fraction
from itertools import product
from math import gcd, pi
import unittest

import numpy as np

from selected_frequencies import data, diagonal, profile, selected, unit_count
from test_prime_steps import read


def e(x):
    return exp(2j*pi*float(x % 1))


def original(m, M, u, h, k, d, y):
    """The inverse frequency modulo Mm and the real Poisson correction."""
    q = M*m
    z = (m*u+h)*pow(y, -1, q) % q
    return Fraction(z*k*pow(d, -1, q), q)-Fraction(h*k, q*d*y)


class SelectionTests(unittest.TestCase):
    def test_reciprocity(self):
        for M, h, m, r in product((12, 1080), (-2, 2), range(1, 25), range(2, 41)):
            q = M*m
            if gcd(q, r) > 1:
                continue
            x, y = pow(r, -1, q), pow(q, -1, r)
            s, t = (r*x-1)//q, (q*y-1)//r
            self.assertEqual(r*x+q*y, 1+q*r*(x*y-s*t))
            for u, k in [(0, 3), (1, -7), (M-1, 2)]:
                phase = Fraction(k*(m*u+h)*x, q)-Fraction(k*h, q*r)
                dual = Fraction(k*u*x, M)-Fraction(k*h*y, r)
                self.assertEqual(phase-dual, k*h*(x*y-s*t))

    def test_fixed_inverse(self):
        for M, u, h, H, K, y in [(12, 0, 2, 120, 4, 25),
                                  (1080, 7, -2, 70, 5, 49),
                                  (1080, 1, 2, 256, 2, 17)]:
            ds = [d for d in range(7, 29) if gcd(d, M) == 1]
            actual = selected(H, y, ds, K, M, u, h)
            for m, z in enumerate(actual, H+1):
                expected = sum(e(original(m, M, u, h, k, d, y))
                               for d in ds if gcd(d*y, m) == 1
                               for k in range(K, 2*K))
                self.assertAlmostEqual(abs(expected-z), 0., places=9)

    def test_weighted_square(self):
        # Repeated factors in y,d,d' are allowed. Use genuinely complex
        # coefficients and include terms with k/d = k'/d' but d != d'.
        M, u, h, y, H = 6, 5, -2, 25, 173
        pairs = [(5, 1), (25, 5), (7, 2), (35, 10), (11, 3)]
        weights = {(d, k): e(Fraction(d+2*k, 13)) for d, k in pairs}
        direct = sum(abs(sum(weights[d, k]*e(original(m, M, u, h, k, d, y))
                             for d, k in pairs if gcd(m, d*y) == 1))**2
                     for m in range(H+1, 2*H+1))
        expanded = 0j
        for (d, k), (b, l) in product(pairs, repeat=2):
            modulus = y*d*b
            n = k*b-l*d
            w = weights[d, k]*weights[b, l].conjugate()
            w *= e(Fraction(u*(k*pow(y*d, -1, M)-l*pow(y*b, -1, M)), M))
            expanded += w*sum(e(Fraction(-h*n*pow(M*m, -1, modulus), modulus))
                              for m in range(H+1, 2*H+1) if gcd(m, modulus) == 1)
        self.assertAlmostEqual(abs(direct-expanded), 0., places=8)

    def test_completion(self):
        # Fourier completion including nonprimitive frequencies and many periods.
        for modulus, N, H in [(25, 5, 6), (27, -6, 94), (49, 1, 255), (35, 14, 17)]:
            unit = [v for v in range(1, modulus) if gcd(v, modulus) == 1]
            interval = range(H+1, 2*H+1)
            direct = sum(e(Fraction(N*pow(m, -1, modulus), modulus))
                         for m in interval if gcd(m, modulus) == 1)
            complete = 0j
            for j in range(modulus):
                ksum = sum(e(Fraction(N*pow(v, -1, modulus)+j*v, modulus))
                           for v in unit)
                if j == 0:
                    self.assertLessEqual(abs(ksum), gcd(N, modulus)+1e-10)
                complete += ksum*sum(e(Fraction(-j*m, modulus)) for m in interval)
            self.assertAlmostEqual(abs(direct-complete/modulus), 0., places=9)

    def test_equal_fractions(self):
        for H, y, ds, K in [(87, 25, [5, 7, 11, 13, 25, 35], 6),
                             (96, 7, list(range(9, 17)), 8)]:
            for d in ds:
                self.assertEqual(unit_count(H, d*y),
                                 sum(gcd(m, d*y) == 1 for m in range(H+1, 2*H+1)))
            exact = 0
            for m in range(H+1, 2*H+1):
                row = [Fraction(k, d) for d in ds if gcd(d*y, m) == 1
                       for k in range(K, 2*K)]
                exact += sum(x == z for x, z in product(row, repeat=2))
            self.assertEqual(diagonal(H, y, ds, K), exact)

    def test_three_local_components(self):
        # The remaining small factor can include arbitrarily high powers.
        # The linear and inverse coefficients both acquire the CRT inverse.
        def ksum(L, a, b):
            return sum(e(Fraction(a*v+b*pow(v, -1, L), L))
                       for v in range(L) if gcd(v, L) == 1)

        for y, d, b, small, Y, D, B in [(7, 11, 13, 1, 7, 11, 13),
                                        (35, 55, 13, 25, 7, 11, 13),
                                        (7, 11, 13*25, 25, 7, 11, 13)]:
            L = y*d*b
            self.assertEqual(L, small*Y*D*B)
            for k, l, j, h in [(1, 2, 1, 2), (3, 5, -4, -2)]:
                M = 6
                n = k*b-l*d
                value = ksum(L, j, -h*n*pow(M, -1, L))
                combined = 1
                for r, num in [(small, n), (Y, n), (D, k*b), (B, -l*d)]:
                    if r > 1:
                        inv = pow(L//r, -1, r)
                        combined *= ksum(r, j*inv, -h*num*inv*pow(M, -1, r))
                self.assertAlmostEqual(abs(value-combined), 0., places=8)

    def test_smooth_completion(self):
        # Gaussian Fourier transform gives the signs and H/L in the
        # whole-integer Poisson formula. Both tails are exponentially small.
        for L, H, n in [(35, 7, 1), (77, 9, -15), (25, 8, 5)]:
            direct = sum(np.exp(-pi*((m-H)/H)**2)*e(Fraction(n*pow(m, -1, L), L))
                         for m in range(-7*H, 9*H+1) if gcd(m, L) == 1)
            total = 0j
            for j in range(-8*L//H, 8*L//H+1):
                ksum = sum(e(Fraction(j*v+n*pow(v, -1, L), L))
                           for v in range(L) if gcd(v, L) == 1)
                total += H/L*np.exp(-pi*(j*H/L)**2)*e(Fraction(-j*H, L))*ksum
            self.assertAlmostEqual(abs(direct-total), 0., places=9)

    def test_archive(self):
        rows = read("selected_frequencies")
        self.assertEqual(len(rows), 22)
        for row in rows:
            K, a, h = (int(row[key]) for key in ("K", "a", "h"))
            A, H, y, ds = data(K, a)
            self.assertEqual([A, H, y, len(ds)],
                             [int(row[k]) for k in ("A", "H", "y", "d_count")])
            d = diagonal(H, y, ds, K)
            self.assertEqual(d, int(row["diagonal"]))
            mean = float(row["second_mean"])
            self.assertAlmostEqual(mean/(A*A), float(row["mean_over_A2"]), places=9)
            self.assertAlmostEqual(mean*H/d, float(row["total_over_diagonal"]), places=8)
            if K <= 3:
                expected = list(profile(K, a))[int(h < 0)]
                np.testing.assert_allclose(list(map(float, row.values())),
                                           list(map(float, expected)), atol=1e-9)
