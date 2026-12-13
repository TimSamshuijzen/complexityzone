"""Checks for the restricted Möbius sums, quadratic phases and energy bounds."""
from collections import Counter
import csv
from math import gcd, isqrt
from pathlib import Path
import unittest

import numpy as np

from common_heights import heights
from mobius_squares import archived, correlation, gram, phase_values, profile, square_rows
from single_twist import mobius


def autocorrelation(v):
    x = np.arange(1, len(v))
    return np.array([0]+[v[x] @ v[a*x % len(v)] for a in x])


def energy(S, p):
    pairs = Counter(a*pow(b, -1, p) % p for a in S for b in S)
    return sum(c*c for c in pairs.values())


class MobiusSquareTests(unittest.TestCase):
    def test_from_vectors(self):
        for p in (41, 257, 631):
            v = np.random.default_rng(p).integers(-4, 5, p)
            x = np.arange(1, p)
            J = isqrt(p)//2
            sums = np.array([v[u*x % p]+v[-u*x % p] for u in range(1, J+1)])
            G = gram(autocorrelation(v), J)
            np.testing.assert_array_equal(sums @ sums.T, 2*G)
            for K in range(1, J):
                A = np.array(list(square_rows(K, autocorrelation(v))))
                self.assertEqual(A[:, 3] @ A[:, 8], 0)
                self.assertEqual(A[:, 3] @ A[:, 9], A[:, 3] @ A[:, 10])

    def test_quadratic_phases(self):
        for p, K in ((41, 2), (257, 4), (631, 5)):
            J = isqrt(p)//2
            mu = mobius(J)
            v = np.random.default_rng(p).normal(size=p)
            x = np.arange(1, p)
            P = phase_values(K, autocorrelation(v))
            for t in (0, 1, 5, p-1):
                def W(X, a):
                    y = np.zeros(p-1, complex)
                    for u in range(1, X+1):
                        y += (v[u*x % p]+v[-u*x % p])*np.exp(2j*np.pi*(a*u*u % p)/p)
                    return np.sum(abs(y)**2)/2
                direct = sum(mu[d]*(W(J//d, d*d*t)-W(K//d, d*d*t)) for d in range(1, J+1))
                self.assertAlmostEqual(direct, P[t], places=9)
            self.assertAlmostEqual(P.mean(), 0, places=10)

    def test_multiplicities(self):
        for p in (41, 257, 631, 1297):
            J = isqrt(p)//2
            seen = Counter()
            differences = Counter()
            for u in range(1, J+1):
                for v in range(1, J+1):
                    a = u*pow(v, -1, p) % p
                    seen[a] += 1
                    seen[-a % p] += 1
                    if u != v:
                        differences[u*u-v*v] += 1
            h = heights(p)
            self.assertEqual([seen[a] for a in range(1, p)], list(J//h[1:]))
            for k, count in differences.items():
                self.assertLessEqual(count, sum(abs(k) % i == 0 for i in range(1, abs(k)+1)))

    def test_slope_strips(self):
        p, J = 1297, 18
        for a, b in ((1, 1), (2, 3), (9, 5), (17, 18)):
            for r in (-3, -1, 1, 4):
                points = [(m, n) for m in range(1, J+1) for n in range(1, J+1)
                          if a*m-b*n == r]
                outputs = [m*pow(n, -1, p) % p for m, n in points]
                self.assertEqual(len(outputs), len(set(outputs)))
                for i, (m, n) in enumerate(points):
                    self.assertEqual(r % gcd(m, n), 0)
                    x = b*n
                    for j, (_, v) in enumerate(points):
                        alpha = outputs[i]*pow(outputs[j], -1, p) % p
                        y = -b*v-r
                        self.assertEqual(((alpha-1)*x*y-r*(x+y)-r*r) % p, 0)
                        if i != j:
                            shift = -r*pow(alpha-1, -1, p) % p
                            self.assertNotEqual((x+shift)*(y+shift) % p, 0)

    def test_restricted_incidence(self):
        p = 41
        rng = np.random.default_rng(1080)
        for size in (2, 6, 15, 25):
            ratios = set(map(int, rng.choice(np.arange(1, p), size, replace=False)))
            left, right = rng.integers(0, 8, size=(2, p-1))
            L, R = np.repeat(np.arange(1, p), left), np.repeat(np.arange(1, p), right)
            hits = sum(int(a)*pow(int(b), -1, p) % p in ratios for a in L for b in R)
            bound = int(right @ right)**2 * energy(ratios, p) * len(L)**2 * int(left @ left)
            self.assertLessEqual(hits**4, bound)

    def test_cubic_envelope(self):
        rng = np.random.default_rng(7)
        p = 101
        for _ in range(8):
            weights = rng.random(600)
            bins = rng.integers(1, p, len(weights))
            n = np.bincount(bins, minlength=p)
            v = np.bincount(bins, weights, minlength=p)
            C = autocorrelation(v)
            self.assertLessEqual(np.sum(C**3), (n @ n)**2 * np.sum(weights**3)**2)

    def test_rectangle_masks(self):
        from common_heights import aggregate, compressed_slots
        from denominator_twists import allowed
        from mobius_squares import geometry, rectangle_bins

        rng = np.random.default_rng(1080)
        for K in (4, 5, 6, 7, 8):
            cells, masks, bits = geometry(K)
            for i in range(len(masks)):
                self.assertEqual(bits[(1 << i) % 67], i)
        with self.assertRaises(ValueError):
            geometry(9)
        for K, p in ((4, 257), (5, 631), (8, 4099)):
            cells, masks, bits = geometry(K)
            vectors = [(1, 1), (1, 2), (2, 1)] if K < 8 else [(5, 7)]
            forms = np.array([(2*m, 5*n, m+7*n) for m, n in vectors])
            coeff, inv, centers, node = compressed_slots(p, K, vectors)
            scales = np.array([3, 10, p-1])
            f, log = rng.normal(size=p), np.arange(p)-1
            coords = np.arange(K, 2*K)
            for t in (t for t in range(1, 25) if allowed(p, K, 1, t)):
                grid = ((coords[:, None]+t*coords) % p).ravel()
                labels = (coeff[:, 0]+t*coeff[:, 1]) % p
                V = aggregate(p, f[scales[:, None]*labels % p], labels, inv, node, len(centers))
                bins = np.array([np.bincount(log[labels[centers[:, 0]]], v, minlength=p-1)
                                 for v in V])
                fast = rectangle_bins(K, p, grid, forms, scales, log, f, cells, masks, bits)
                np.testing.assert_allclose(fast, bins, atol=1e-10)

    def test_prefix_bound(self):
        for K, C in archived():
            p, J = len(C), isqrt(len(C))//2
            G = gram(C, J)
            mu = mobius(J)
            running = np.zeros(p)
            maximum = np.zeros(p)
            total = 0.
            multiplicity = np.zeros(p, dtype=int)
            for d in range(1, J+1):
                X = J//d
                u, v = np.indices((X, X))+1
                keep = (u != v) & (d*np.maximum(u, v) > K)
                freq = (d*d*(u*u-v*v) % p)[keep]
                entries = G[:X, :X][keep]
                total += entries @ entries
                multiplicity += np.bincount(freq, minlength=p)
                bins = np.bincount(freq, weights=entries, minlength=p)
                running += mu[d]*np.fft.fft(bins).real
                maximum = np.maximum(maximum, abs(running))
            np.testing.assert_allclose(running, phase_values(K, C), atol=1e-14)
            levels = (J-1).bit_length()+1
            self.assertLessEqual(np.mean(maximum**2), levels**2*multiplicity.max()*total)

    def test_correlation_archive(self):
        path = Path(__file__).with_name("common_heights.csv")
        with path.open() as f:
            earlier = list(csv.DictReader(f))
        for K, C in archived():
            h = heights(len(C))
            for row in earlier:
                if int(row["K"]) != K:
                    continue
                total = C[h == int(row["height"])].sum()
                self.assertAlmostEqual(total, float(row["first_signed"]), places=14)
            if K == 4:
                np.testing.assert_allclose(C, correlation(K), atol=1e-14)
        with self.assertRaises(ValueError):
            correlation(3)

    def test_summary_archive(self):
        path = Path(__file__)
        for name, f in (("squares", lambda k, c: [profile(k, c)]), ("scales", square_rows)):
            table = np.loadtxt(path.with_name("mobius_"+name+".csv"), skiprows=1, delimiter=",")
            expected = [row for K, C in archived() for row in f(K, C)]
            np.testing.assert_allclose(table, expected, atol=1e-14)

    def test_constant_character(self):
        # A constant vector normalized to mass one leaves the full band density.
        p, K = 1297, 6
        C = autocorrelation(np.full(p, 1/(p-1)))
        h = heights(p)
        S = (K < h) & (h <= isqrt(p)//2)
        self.assertAlmostEqual(phase_values(K, C)[0], S.sum()/(p-1))
        self.assertAlmostEqual(phase_values(K, C).mean(), 0, places=12)
        with self.assertRaises(ValueError):
            list(square_rows(20, C))


if __name__ == "__main__":
    unittest.main()
