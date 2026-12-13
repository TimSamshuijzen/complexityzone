"""Direct checks for prime squares, the residue classes and the step ranges."""
from fractions import Fraction as Q
from itertools import product
from math import gcd, prod
import unittest

import numpy as np

from kloosterman_boxes import rectangle, slopes, trace, units
from prime_squares import complete_lifts, corners, lift_counts, profile
from test_kloosterman_boxes import kl
from test_mixed import factors
from test_prime_steps import read


def direct(p, pairs):
    q = p*p
    f = trace(q)
    u = np.asarray(units(q))
    values = np.ones((u.size, u.size))
    for x, y in pairs:
        values *= f[(u[:, None]*x+u*y) % q]
    return np.sum(values)


def split(y, d, b, j):
    def part(m, cofactor, max_power):
        return prod(p**e for p in set(factors(m))
                    if (e := factors(m).count(p)) <= max_power and cofactor % p)
    q = part(y, d*b*j, 2)
    D = part(d, y*b, d.bit_length())
    B = part(b, y*d, b.bit_length())
    return q, D, B, y*d*b//(q*D*B)


def loss(h, r, a, k):
    return (16*(2*k+(a+r)/2-h) + max(0, r-3*a) + max(0, r-a-4*k)
            - min(r-a, a+r-h))


class PrimeSquareTests(unittest.TestCase):
    def test_trace_at_all_arguments(self):
        for p in (3, 5, 7, 11, 13, 17):
            q = p*p
            lifted = np.zeros(q, dtype=complex)
            for x in units(q):
                lifted[x*x % q] += np.exp(4j*np.pi*x/q)
            np.testing.assert_allclose(trace(q), lifted, atol=1e-12)

    def test_ramanujan_weights(self):
        for p in (3, 5, 7, 11):
            for a, b, c, d in product(range(1, 4), repeat=4):
                pairs = corners([(a, b, c, d)])
                self.assertAlmostEqual(direct(p, pairs), lift_counts(p, pairs)[2], places=7)
            for pairs in [[(0, 0)], [(p, 1)], [(1, p)], [(p, 1), (0, 1)],
                          [(1, 0), (1, p)], [(0, 1)]*16, [(1, 1)]*16]:
                self.assertAlmostEqual(direct(p, pairs), lift_counts(p, pairs)[2], delta=1e-5)

    def test_same_reduction_different_sign(self):
        for row, expected in [(1, (2864, 2592, 5953400)), (18, (2864, 0, -413848)),
                              (35, (2864, 6, -399109))]:
            pairs = corners([(1, 2, 1, 2)]*3 + [(row, 2, 1, 2)])
            self.assertEqual(lift_counts(17, pairs), expected)
            self.assertAlmostEqual(direct(17, pairs), expected[2], delta=1e-6)

    def test_row_balance(self):
        p = 17
        for index in range(4):
            total = full = 0
            base = [1, 2, 1, 2]
            for i in range(p):
                last = base.copy()
                last[index] += p*i
                E, L, C = lift_counts(p, corners([base]*3+[last]))
                self.assertEqual(E, 2864)
                total += C
                full += L
            self.assertEqual(full, 2864)
            self.assertEqual(total, 0)

    def test_complete_lifts(self):
        for p in (3, 5, 7):
            q = p*p
            f = trace(q)
            for residues in ([0], [1], [1, 2], [0, 2], range(p)):
                expected = complete_lifts(p, residues)
                t = np.array([a+p*i for a in residues for i in range(p)])
                total = 0.
                for u, v in product(units(q), repeat=2):
                    matrix = f[(u*t[:, None]+v*t) % q]
                    total += rectangle(matrix)**4
                self.assertAlmostEqual(total, expected, delta=1e-10*max(expected, .001))
            self.assertAlmostEqual(complete_lifts(p, range(p)), (p-1)**6/p**10)

    def test_mixed_moduli(self):
        M, h = 1080, 2
        for y, d, b, j in [(49, 11, 1, 1), (49, 11, 1, 7), (49, 11, 1, 49),
                            (49, 7, 11, -2), (7, 121, 1, 11), (7, 11, 11, 2),
                            (343, 1, 1, -7), (49*11, 1, 1, 11), (49*11, 1, 1, 7)]:
            q, D, B, V = split(y, d, b, j)
            L = y*d*b
            self.assertEqual(q*D*B*V, L)
            self.assertTrue(all(gcd(m, L//m) == 1 for m in (q, D, B, V)))
            for k, l in [(2, 3), (d, b), (1, 1)]:
                n = k*b-l*d
                value = kl(L, j, -h*n*pow(M, -1, L))
                combined = 1.
                if q > 1:
                    u, v = slopes(q, d, b, j, y//q, M, h)
                    combined *= trace(q)[(u*k+v*l) % q]
                for m, z in [(D, k*b), (B, -l*d), (V, n)]:
                    if m > 1:
                        inv = pow(L//m, -1, m)
                        combined *= kl(m, j*inv, -h*z*inv*pow(M, -1, m))
                self.assertAlmostEqual(abs(value-combined), 0., places=9)
                if y % 49 == 0 and d*b % 7 and j % 7 == 0 and j % 49 and n % 7:
                    self.assertAlmostEqual(abs(value), 0., places=9)

    def test_class_projection(self):
        rng = np.random.default_rng(1080)
        for P in (3, 7, 19):
            v = np.arange(P)
            f = trace(49)[(3*v[:, None]+2*v) % 49]
            for V in (1, 2, 4, 7, 23):
                a = rng.normal(size=P)+1j*rng.normal(size=P)
                b = rng.normal(size=(P, V))+1j*rng.normal(size=(P, V))
                a[0] = 0
                w = b[:, v % V]*a
                bound = V**.25*np.mean(abs(w)**2)**.5*rectangle(f)**.25
                self.assertLessEqual(abs(np.mean(w*f)), bound+1e-12)
        # Equality with singleton classes and equal singular values.
        f = np.eye(7)
        self.assertAlmostEqual(np.mean(f*f), 7**.25*np.mean(f*f)**.5*rectangle(f)**.25)

    def test_local_charges(self):
        for m, x, z, n in product(range(7), repeat=4):
            u, g = x+z, min(n, m+x+z)
            if not m and (not u or (u == 1 and n == 0)):
                continue
            if m in (1, 2) and u+n == 0:
                continue
            cost = 5*m+4*u+8*g+min(x, z)-15*(u+n)
            if (m, u, n) == (2, 0, 1):
                self.assertEqual(cost, 3)
                cost -= Q(5, 2)
            limit = -16 if not m else (5*m if m >= 3 else int(m == 2)*Q(1, 2))
            self.assertLessEqual(cost, limit)

    def test_boundary_boxes(self):
        for t in (Q(16, 169), Q(25, 373)):
            h = (4-2*t)/7
            r = 1+t-h
            a = h-r+2*t if t == Q(16, 169) else t+h/2
            self.assertEqual(loss(h, r, a, t), 0)
            self.assertLess(loss(h, r, a-Q(1, 1000), t), 0)
        h = Q(23, 42)
        self.assertEqual(loss(h, h, 2*(2*h-1), 2*h-1), 0)
        self.assertEqual(loss(Q(6), Q(6), Q(2), Q(1)), -2)

    def test_archive(self):
        rows = read("prime_squares")
        self.assertEqual([int(row["p"]) for row in rows], [7, 11, 13, 17, 19, 23, 29, 31, 37])
        for row in rows:
            p, P, a, b = map(float, row.values())
            self.assertLess((P-1)**2, p)
            self.assertLess(p, P**2)
            self.assertAlmostEqual(a/p**.5, b, places=8)
            if p <= 17:
                np.testing.assert_allclose(list(map(float, profile(int(p)))), [p, P, a, b])
