"""Cross-check overlap estimates against ordered rectangles and direct masks."""
import csv
from itertools import product
from pathlib import Path
import unittest

import numpy as np

from kloosterman_boxes import sample, trace
from rectangle_overlaps import (energies, evaluate, mask_variance, pairs,
                                profile, rectangles, selected)
from selected_rectangles import split


class RectangleOverlapsTest(unittest.TestCase):
    def test_selected_means_and_transpose(self):
        for K in (3, 4, 5):
            p, n, mean, P = selected(K, block=13)
            _, _, other, Q = selected(K, h=-2)
            np.testing.assert_allclose(other, mean.T, atol=1e-13)
            np.testing.assert_allclose(Q, P.T, atol=1e-13)
            f = trace(p)
            t = np.arange(K, 2*K)
            first = second = 0.
            for (u, v), weight in sample(p, K).items():
                matrix = f[(u*t[:, None]+v*t) % p]
                value = split(matrix)[2]
                first += weight*value
                second += weight*value**2
            self.assertAlmostEqual(first/n, 4*mean.sum()/K**4)
            self.assertAlmostEqual(second/n, P[0, 0])

    def test_all_intersections(self):
        K = 5
        t = np.arange(K, 2*K)
        A = trace(631)[(11*t[:, None]+29*t) % 631]
        B = rectangles(A)
        P = energies(B, K)
        labels = list(map(set, pairs(K)))
        by_size = np.zeros((3, 3))
        for i, j, l, m in product(range(len(labels)), repeat=4):
            r, c = len(labels[i] & labels[l]), len(labels[j] & labels[m])
            by_size[r, c] += B[i, j]*B[l, m]*(4/K**4)**2
        choose = np.array([[1, 1, 1], [0, 1, 2], [0, 0, 1]])
        np.testing.assert_allclose(P, choose @ by_size @ choose.T, atol=1e-12)
        self.assertAlmostEqual(evaluate(P, -1), by_size[0, 0])
        self.assertAlmostEqual(P[0, 0]-evaluate(P, -1), by_size.sum()-by_size[0, 0])

    def test_exact_random_restriction(self):
        K = 4
        _, _, mean, _ = selected(K)
        for B in (mean, rectangles(trace(257)[np.arange(16).reshape(4, 4)])):
            P = energies(B, K)
            full = B.sum()*4/K**4
            i, j = pairs(K).T
            for prob in (0.25, 0.6, 1.):
                total = variance = 0.
                for mask in product((0, 1), repeat=2*K):
                    weight = prob**sum(mask)*(1-prob)**(2*K-sum(mask))
                    x, y = np.array(mask).reshape(2, K)
                    estimate = (x[i]*x[j]) @ B @ (y[i]*y[j])*4/(K*prob)**4
                    total += weight*estimate
                    variance += weight*(estimate-full)**2
                self.assertAlmostEqual(total, full)
                self.assertAlmostEqual(variance, mask_variance(P, prob))

    def test_independent_sample_energy(self):
        for K in (3, 4):
            p, n, mean, _ = selected(K)
            weights = sample(p, K)
            t = np.arange(K, 2*K)
            f = trace(p)
            matrices = np.array([f[(u*t[:, None]+v*t) % p] for u, v in weights])
            probs = np.array(list(weights.values()))/n
            direct = 0.
            for A, mass in zip(matrices, probs):
                # Apply the ordered statistic to each entrywise product.
                direct += mass*(split(matrices*A)[2] @ probs)
            self.assertAlmostEqual(direct, 4*np.sum(mean**2)/K**4, places=12)

    def test_complete_gram(self):
        # Exercise both families, including internal proportionalities.
        p, K = 257, 4
        f = trace(p)
        t = np.arange(K, 2*K)
        E = pairs(K)
        n = len(E)**2
        proportional = np.array([t[i]*t[l] == t[j]*t[k]
                                 for (i, j), (k, l) in product(E, repeat=2)])
        gram = np.zeros((n, n))
        for u in range(1, p):
            v = np.arange(1, p)
            A = f[(u*t[:, None]+v[:, None, None]*t) % p]
            vectors = rectangles(A).reshape(p-1, n)
            gram += vectors.T @ vectors/p**2
        w = np.sin(np.arange(n))
        majorant = 0.
        for group in (proportional, ~proportional):
            self.assertTrue(group.any())
            sub = gram[np.ix_(group, group)]
            bound = np.max(abs(sub).sum(axis=1))
            self.assertLessEqual(np.linalg.eigvalsh(sub)[-1], bound+1e-12)
            majorant += bound*np.sum(w[group]**2)
        self.assertLessEqual(w @ gram @ w, 2*majorant+1e-12)

    def test_archived_data(self):
        with Path(__file__).with_name("rectangle_overlaps.csv").open() as stream:
            rows = list(csv.reader(stream))[1:]
        self.assertEqual(len(rows), 8)
        for K, row in enumerate(rows, start=3):
            np.testing.assert_allclose(list(map(float, profile(K))), list(map(float, row)),
                                       atol=2e-12, rtol=1e-10)


if __name__ == "__main__":
    unittest.main()
