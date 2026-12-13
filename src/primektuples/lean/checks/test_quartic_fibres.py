"""Exact point counts and independent transform checks for quartic fibres."""
import csv
from fractions import Fraction
from itertools import combinations, product
from math import gcd, sqrt
from pathlib import Path
import unittest

import numpy as np

from gap_averages import all_gaps, denominators
from kloosterman_boxes import trace
from quartic_fibres import EXAMPLES, coefficients, counts, critical, profile


class QuarticFibreTest(unittest.TestCase):
    def test_projective_orbits(self):
        for p in (7, 11, 13):
            c = (1, 4, 2, 3)
            C, P = counts(p, c)
            levels = np.zeros(p, dtype=int)
            omitted = both = 0
            for other in product(range(1, p), repeat=3):
                w = (1,)+other
                L = sum(x*y for x, y in zip(c, w)) % p
                B = sum(pow(x, -1, p) for x in w) % p
                if L == 0:
                    omitted += 1
                    both += B == 0
                else:
                    levels[L*B % p] += 1
            self.assertEqual(omitted, p*p-3*p+3)
            self.assertEqual(C, both)
            np.testing.assert_array_equal(levels, P)

    def test_nodes_from_roots(self):
        for p, roots in ((73, (1, 2, 32, 21)), (101, (1, 8, 4, 7))):
            c = tuple(x*x % p for x in roots)
            self.assertEqual((c[0]+c[1]-c[2]-c[3]) % p, 0)
            levels = np.zeros(p, dtype=int)
            for signs in product((1, -1), repeat=3):
                root = roots[0]+sum(s*x for s, x in zip(signs, roots[1:]))
                levels[root*root % p] += 1
            np.testing.assert_array_equal(levels, critical(p, c))
        self.assertEqual(critical(101, (1, 64, 16, 49)).max(), 2)

    def test_boundary_rank(self):
        pairs = list(map(set, combinations(range(5), 2)))
        P = np.array([[int(a.isdisjoint(b)) for b in pairs] for a in pairs])
        self.assertTrue(np.array_equal(P@P, 2*np.eye(10)-P+np.ones((10, 10))))
        diag = -2*np.eye(10, dtype=int)
        rows = [list(map(Fraction, row)) for row in np.block([[diag, P], [P, diag]]).tolist()]
        rank = 0
        for j in range(20):
            pivot = next((i for i in range(rank, 20) if rows[i][j]), None)
            if pivot is None:
                continue
            rows[rank], rows[pivot] = rows[pivot], rows[rank]
            for i in range(rank+1, 20):
                f = rows[i][j]/rows[rank][j]
                rows[i] = [x-f*y for x, y in zip(rows[i], rows[rank])]
            rank += 1
        self.assertEqual(rank, 16)

    def test_paired_frequencies(self):
        for p in (7, 13, 73):
            a, b, c, d = (1, 4, 2, 3)
            f = trace(p)
            t = np.arange(p)
            full = f[np.outer(t, [a, b, c, d]) % p].prod(axis=1)
            raw = np.fft.fft(full)/p
            for n in range(p):
                total = 0j
                hits = 0
                for u in range(1, p):
                    if u == n:
                        continue
                    v = (n-u) % p
                    x = a*b*pow(u, -2, p) % p
                    y = c*d*pow(v, -2, p) % p
                    hits += x == y
                    phase = (a+b)*n*pow(u*v, -1, p) % p
                    total += np.exp(2j*np.pi*phase/p)*f[x]*f[y]
                self.assertLessEqual(hits, 2)
                self.assertAlmostEqual(abs(raw[n]-(total-1-2/p)/p), 0, places=11)

    def test_energy_and_completion(self):
        p, h, J = 83, 2, 9
        r = np.arange(1, p)
        f = trace(p)
        kernel = f[np.outer(r, r) % p]
        np.testing.assert_allclose(kernel.T @ kernel,
                                   p*np.eye(p-1)-(1+1/p), atol=1e-10)
        C, P = counts(p, (1, 4, 2, 3))
        residual = P[1:]-(p*p-4*p+11)
        self.assertEqual(residual.sum(), C-6*p+4)
        n = np.arange(1, p)
        inv = np.array([pow(i, -1, p) for i in range(1, p)])
        for a in (1, 2, 7):
            js = np.arange(1, J//a+1)
            direct = f[(h*a*np.outer(r, js)) % p].sum(axis=1)
            window = np.exp(2j*np.pi*np.outer(n, js)/p).sum(axis=1)
            phases = np.exp(2j*np.pi*((h*a*np.outer(r, inv)) % p)/p)
            np.testing.assert_allclose(phases @ window/sqrt(p), direct, atol=1e-10)

    def test_sample(self):
        K, p, h = 3, 83, 2
        n, values = all_gaps(p, K)
        rebuilt = correction = 0.
        f = trace(p)
        for d, e in denominators(p, K):
            js = [j for j in range(1, K*K+1) if gcd(j, d*e) == 1]
            w = f[h*np.outer(np.arange(1, p), js) % p].sum(axis=1)
            for x, X in combinations(range(K, 2*K), 2):
                for y, Y in combinations(range(K, 2*K), 2):
                    c = coefficients(p, d, e, (x, X), (y, Y))
                    C, P = counts(p, c)
                    rebuilt += 4*(P[1:]-(p*p-4*p+11)) @ w / p**1.5
                    correction -= 4*len(js)*(2*p+(p+1)*(p-5-C))/p**2
        self.assertAlmostEqual((rebuilt+correction)/(n*K**4), values[0, h-1], places=12)

    def test_archive(self):
        path = Path(__file__).with_name("quartic_fibres.csv")
        with path.open(newline="") as f:
            saved = list(csv.reader(f))[1:]
        self.assertEqual(len(saved), len(EXAMPLES))
        for args, row in zip(EXAMPLES, saved):
            np.testing.assert_allclose(np.array(profile(*args), dtype=float),
                                       np.array(row, dtype=float), atol=1e-9, rtol=0)


if __name__ == "__main__":
    unittest.main()
