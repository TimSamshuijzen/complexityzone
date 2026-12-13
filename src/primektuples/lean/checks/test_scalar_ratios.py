"""Independent checks for the scalar pair estimates."""
from collections import Counter
import csv
from math import gcd
from pathlib import Path
import unittest

import numpy as np

from gap_averages import directions
from kloosterman_boxes import trace
from product_matrices import arithmetic, grouped_energies
from scalar_ratios import all_gaps, fixed, heights, line_fft, powers, profile
from selected_rectangles import next_prime, split


class ScalarRatiosTest(unittest.TestCase):
    def test_integer_and_field_heights(self):
        # Distinct rational lifts can give the same field ratio when J^2 > p.
        p, J = 61, 9
        js = list(range(1, J+1))
        m = heights(js)
        lifts = Counter()
        ratios = Counter()
        products = Counter()
        for j in js:
            for k in js:
                g = gcd(j, k)
                lifts[j//g, k//g] += 1
                self.assertEqual(m[j-1, k-1], max(j//g, k//g))
                weight = (2*j-7)*(2*k-7)
                ratios[k*pow(j, -1, p) % p] += weight
                products[j*k % p] += weight
        for (a, b), count in lifts.items():
            self.assertEqual(count, J//max(a, b))
        self.assertGreater(len(lifts), len(ratios))
        self.assertEqual(sum(v*v for v in ratios.values()),
                         sum(v*v for v in products.values()))

    def test_all_pairs_fixed(self):
        for K in (3, 4):
            _, triples, _, A = arithmetic(K)
            E = grouped_energies(triples, A)
            n, (diag, signed, low, absolute) = fixed(K)
            self.assertAlmostEqual(diag, n*E[7])
            self.assertAlmostEqual(diag+signed, n*E[3])
            values = []
            for (d, e, j), matrix in zip(triples, A):
                for (_, _, k), other in zip_same_line(d, e, triples, A):
                    if j != k and max(j, k) <= 3*gcd(j, k):
                        values.append(split(matrix*other)[2])
            self.assertAlmostEqual(low, sum(values)/n)
            self.assertAlmostEqual(absolute, sum(abs(v) for v in values)/n)
            self.assertAlmostEqual(fixed(K, L=1)[1][-1], 0.)
            self.assertAlmostEqual(fixed(K, L=K*K)[1][-2], signed)

    def test_fft_against_every_gap_and_ratio(self):
        p = 31
        t = powers(p)
        self.assertEqual(sorted(t), list(range(1, p)))
        B = np.random.default_rng(42).standard_normal((p-1, 7))
        ix = np.array([3, 6, 8, 29])
        diag, off, corr = line_fft(B, ix)
        for i in range(p-1):
            C = B[(ix+i) % (p-1)]
            self.assertAlmostEqual(diag[i], np.sum(C*C))
            self.assertAlmostEqual(diag[i]+off[i], np.sum(C.sum(axis=0)**2))
            self.assertAlmostEqual(corr[i], np.sum(B*np.roll(B, -i, axis=0))/(p-1))

    def test_direct_gap_average(self):
        K = 3
        p = next_prime(K**4)
        (diag, off), absolute = all_gaps(K)
        direct = np.array([fixed(K, h)[1][:2] for h in range(1, p)])
        np.testing.assert_allclose(direct.T, [diag, off], atol=1e-12)
        x = np.arange(K, 2*K)
        f = trace(p)
        total = n = 0
        for u, v, js in directions(p, K):
            n += len(js)
            corners = (u*x[:, None]+v*x) % p
            A = f[np.arange(1, p)[:, None, None]*corners % p]
            for j in js:
                for k in js:
                    if j != k:
                        ix = k*pow(j, -1, p)*np.arange(1, p) % p
                        total += abs(split(A*A[ix-1])[2].mean())
        self.assertAlmostEqual(absolute, total/n)

    def test_twisted_ratio_and_coset(self):
        p = 31
        t = powers(p)
        log = np.zeros(p, dtype=int)
        log[t] = np.arange(p-1)
        H = trace(p)[t]
        j, k = 4, 7
        r = log[k]-log[j]
        pair = H[(log[t]+log[j]) % (p-1)]*H[(log[t]+log[k]) % (p-1)]
        for a in range(p-1):
            chi = np.exp(2j*np.pi*a*log[t]/(p-1))
            C = np.mean(chi*H*np.roll(H, r))
            self.assertAlmostEqual(np.mean(chi*pair), C*chi[log[k]].conjugate())
        for m in (1, 2, 5, 6, 8, 30):
            c = gcd(m, p-1)
            mean = np.mean(pair[(log[2]+m*log[t]) % (p-1)])
            expansion = sum(np.mean(pair*np.exp(2j*np.pi*a*(log[t]-log[2])/c))
                            for a in range(c))
            self.assertAlmostEqual(mean, expansion)

    def test_inertia_weights(self):
        weights = [-5, -3, -3, -3, -1, -1, 0, 0]
        counts = Counter(i-j for i in weights for j in weights)
        self.assertEqual([counts[i] for i in range(6)], [18, 4, 9, 6, 2, 2])
        self.assertEqual(sum(i*counts[i] for i in range(1, 6)), 58)
        # Try removing paired translates at each possible spacing.
        for shift in range(6):
            pool = Counter(weights)
            while pool:
                x = min(pool)
                pair = Counter([x, x+shift])
                if any(pool[y] < v for y, v in pair.items()):
                    break
                pool -= pair
            self.assertTrue(pool)

    def test_archived(self):
        with Path(__file__).with_name("scalar_ratios.csv").open() as f:
            rows = list(csv.reader(f))[1:]
        for row in rows:
            K = int(row[0])
            self.assertEqual(bool(row[-1]), K <= 7)
            expected = profile(K, K <= 5)
            stop = len(row) if K <= 5 else 7
            np.testing.assert_allclose(np.array(row[:stop], float),
                                       np.array(expected[:stop], float), atol=1e-11)

    def test_inputs(self):
        for args in [(2,), (3, 83), (3, 1, 0)]:
            with self.assertRaises(ValueError):
                fixed(*args)
        with self.assertRaises(ValueError):
            all_gaps(2)


def zip_same_line(d, e, triples, matrices):
    mask = (triples[:, 0] == d) & (triples[:, 1] == e)
    return zip(triples[mask], matrices[mask])


if __name__ == "__main__":
    unittest.main()
