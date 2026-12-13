"""Independent checks for the fixed-row sums and the determinant masks."""
import csv
from itertools import product
from math import gcd
from pathlib import Path
import unittest

import numpy as np

from fixed_triangles import sample
from gap_averages import directions
from kloosterman_boxes import trace
from large_determinants import centered, determinants, mean_rectangles, profile, signed_stats
from scalar_ratios import features
from selected_rectangles import next_prime
from shared_cells import line_data


class LargeDeterminantsTests(unittest.TestCase):
    def test_centering(self):
        for K in (4, 5, 6):
            p, B = next_prime(K**4), sample(K)[0] + [(5, 2), (7, 1), (1, 0), (7, -1)]
            f = trace(p)
            u, v, _ = next(directions(p, K))
            direct = features(p, K, u, v, f, 2*np.arange(p) % p).mean(axis=0)
            np.testing.assert_allclose(mean_rectangles(p, K, u, v, f), direct, atol=1e-14)
            for S in ((2, 1, 7), (2, 0, 5), (2, 0, 0)):
                _, A = line_data(p, K, u, v, f, B, (2, 0, 5), S, True)
                r = [(S[1]*m+S[2]*n) % p for m, n in B]
                expected = A[np.arange(len(B)), r] - A.mean(axis=1)
                np.testing.assert_allclose(centered(p, K, u, v, f, B, S=S),
                                           expected, atol=1e-13)

    def test_earlier_off_diagonal(self):
        with Path(__file__).with_name("shared_cells.csv").open() as f:
            earlier = list(csv.DictReader(f))
        for K in (4, 5, 6):
            p, B = next_prime(K**4), sample(K)[0]
            det, f = determinants(B), trace(p)
            Z = np.stack([centered(p, K, u, v, f, B) for u, v, _ in directions(p, K)])
            stats = signed_stats(Z, det, det % p != 0, 5, 2)
            self.assertAlmostEqual(stats[0], float(earlier[K-3]["pencil_off"]), places=13)
            self.assertAlmostEqual(stats[8], stats[0]+float(earlier[K-3]["pencil_diag"]),
                                   places=13)

    def test_full_field_gram(self):
        for q in (2, 3, 5, 7, 11):
            B = list(product(range(q), repeat=2))[1:]
            d = determinants(B) % q
            for a in range(1, q):
                M = (d == a).astype(float)
                G = q*np.eye(len(B))+np.ones_like(M)-(d == 0)
                np.testing.assert_array_equal(M @ M.T, G)
                self.assertTrue(np.all(M.sum(axis=0) == q))
                self.assertTrue(np.all(M.sum(axis=1) == q))
                C = M-q/(q*q-1)
                self.assertLessEqual(np.linalg.norm(C, 2)**2, q+1e-10)

    def test_signed_contraction_and_tail(self):
        rng = np.random.default_rng(42)
        L = 8
        B = [(m, n) for m in range(1, L+1) for n in range(-L, L+1) if gcd(m, n) == 1]
        d = determinants(B)
        Z = rng.normal(size=(27, len(B)))
        M = (d >= L*L//2) & (d % 83 != 0)
        q, keep = 7, 9
        stats = signed_stats(Z, d, M, q, keep)
        signed, mass, _, _, _, tail, _, err, total, overlap, first = stats
        expected = np.array([z @ M @ z for z in Z])
        self.assertAlmostEqual(signed, expected.mean())
        self.assertAlmostEqual(mass, np.mean([abs(z) @ M @ abs(z) for z in Z]))
        buckets = [np.mean([z @ (M & (d % q == a)) @ z for z in Z]) for a in range(1, q)]
        self.assertAlmostEqual(err, max(abs(t-signed*q/(q*q-1)) for t in buckets))
        # Independently remove the leading singular vectors from the sample.
        _, s, V = np.linalg.svd(Z, full_matrices=False)
        self.assertAlmostEqual(overlap, V[0].sum()**2/len(B))
        self.assertAlmostEqual(first, (s[0]*V[0].sum())**2/len(Z))
        self.assertAlmostEqual(total, (Z.T @ Z).sum()/len(Z))
        R = Z - (Z @ V[:keep].T) @ V[:keep]
        self.assertAlmostEqual(tail, np.mean([z @ M @ z for z in R]))
        self.assertLessEqual(abs(tail), np.linalg.norm(M)*(s @ s)/len(Z)/np.sqrt(keep))

    def test_mask_approximation(self):
        L = 18
        B = [(m, n) for m in range(1, L+1) for n in range(1, L+1) if gcd(m, n) == 1]
        d = determinants(B)
        M = (2*abs(d) >= L*L).astype(float)
        sv = np.linalg.svd(M, compute_uv=False)
        for step in (2, 3, 6):
            reps = np.asarray(B)//step*step
            x, y = reps.T
            h = np.outer(x, np.asarray(B)[:, 1])-np.outer(y, np.asarray(B)[:, 0])
            self.assertLessEqual(np.max(abs(h-d)), 2*step*L)
            A = (2*abs(h) >= L*L).astype(float)
            rank_bound = len(set(map(tuple, reps)))
            self.assertLessEqual(sv[rank_bound:] @ sv[rank_bound:],
                                 np.sum((M-A)**2) + 1e-9)

    def test_outer_band(self):
        for L in range(2, 12):
            B = list(product(range(1, L+1), repeat=2))
            d = determinants(B)
            for H in range(L, L*L+1):
                gap = L*L - d
                m, n = np.asarray(B).T
                domain = ((L-m[:, None])*L <= H) & ((L-n[None, :])*L <= H)
                domain &= n[:, None]*m[None, :] <= H
                self.assertFalse(np.any((gap <= H) & ~domain))
                bound = (1+H//L)**2 * sum(min(L, H//j) for j in range(1, L+1))
                self.assertLessEqual(np.count_nonzero(gap <= H), bound)

    def test_centered_counterexample(self):
        p = 83
        B = [(2, 1), (3, 1), (1, 2), (1, 3)]
        m, n = np.asarray(B).T
        b, c = np.array(list(product(range(p), repeat=2))).T
        r = (b[:, None]*m + c[:, None]*n) % p
        at = (m+7*n) % p
        Z = (r == at).astype(float) - ((r != 0) & (r != 2*m))/(p-2)
        np.testing.assert_allclose(Z.mean(axis=0), 0., atol=1e-14)
        G = Z.T @ Z/len(Z)
        np.testing.assert_allclose(G-np.diag(np.diag(G)), 0., atol=1e-14)
        selected = Z[p+7]
        self.assertTrue(np.all(selected > 0.9))
        self.assertGreater(selected @ (abs(determinants(B)) >= 4) @ selected, 1.)

    def test_archive(self):
        with Path(__file__).with_name("large_determinants.csv").open() as f:
            rows = list(csv.reader(f))[1:]
        self.assertEqual([int(row[0]) for row in rows], list(range(4, 11)))
        for row in rows:
            K = int(row[0])
            if K <= 7:
                np.testing.assert_allclose(np.array(row, float),
                                           np.array(profile(K), float), atol=1e-13)

    def test_reject(self):
        with self.assertRaises(ValueError):
            profile(3)
        with self.assertRaises(ValueError):
            centered(5, 2, 1, 1, np.zeros(5), [(1, 1)], S=(3, 1, 7))


if __name__ == "__main__":
    unittest.main()
