"""Direct pair enumeration, shared edge deletion, and arithmetic archive checks."""
import csv
from itertools import permutations
from pathlib import Path
import unittest

import numpy as np

from two_root_tail import CASES, FIELDS, THRESHOLDS, accumulate, calculate


def direct(M, levels):
    K = len(M)
    G = M @ M.T/K
    z = G**2
    r = z-(M**2 @ (M**2).T)/K**2
    np.fill_diagonal(r, 0)
    out = np.zeros((2, len(levels), len(FIELDS)))
    for j, edge in enumerate((z, r)):
        energies = edge.sum(axis=1)
        for i, t in enumerate(levels):
            w = energies*(energies > t)
            row = out[j, i]
            row[0] = np.mean(energies > t)
            row[1] = np.mean(w**3)
            row[8] = energies.mean()**3
            row[9] = max(energies.mean(), 0)**3
            for x, y in permutations(range(K), 2):
                u, v = energies[[x, y]]
                a, b = [sum(edge[i0, k] for k in range(K) if k != other)
                        for i0, other in ((x, y), (y, x))]
                prod = sum(G[x, k]*G[k, y] for k in range(K) if k not in (x, y))
                if min(u, v) > t:
                    row[2:4] += [1, (u*v)**3]
                    row[10:12] += z[x, y]*np.array([(G @ G)[x, y]**2, prod**2])
                    if min(a, b) > t:
                        row[6:8] += [1, (u*v)**3]
                        row[12] += z[x, y]*prod**2
                if min(a, b) > t:
                    row[4:6] += [1, (a*b)**3]
            row[2:8] /= K*(K-1)
            row[10:] /= K
    return out


class TwoRootTailTests(unittest.TestCase):
    def test_distinct_pairs(self):
        # Binary fractions include ties at thresholds and negative centered edges.
        for M in (np.array([[1., 2., -2., 1.], [2., 1., 1., 1.],
                            [-2., -1., -1., -1.], [0., 0., 0., 0.]]),
                  np.ones((4, 4)), np.random.default_rng(42).normal(size=(7, 7))):
            K = len(M)
            out = np.zeros((2, len(THRESHOLDS), len(FIELDS)))
            accumulate(M, THRESHOLDS, out, np.empty((2, K, K)),
                       np.empty((2, K)), np.empty_like(M))
            out[:, :, 0:2] /= K
            out[:, :, 2:8] /= K*(K-1)
            out[:, :, 10:] /= K
            np.testing.assert_allclose(out, direct(M, THRESHOLDS), atol=1e-12)

    def test_five_factors(self):
        for K in (4, 7, 11):
            M = np.random.default_rng(K).normal(size=(K, K))
            G = M @ M.T/K
            W = G-np.diag(np.diag(G))
            U = W @ W
            z, d = W**2, (G**2).sum(axis=1)
            D = (z**2).sum()
            B = np.trace(G @ G @ G)/K
            L = np.sum(z*U**2)/K
            H = np.mean(d**4)
            self.assertLessEqual(L, 16**0.3*K**(-0.2)*D**0.4*B**0.4*H**0.4)
            D10 = (z**5).sum()
            tenth = (D10**(1/21)*D**(8/21)*(16*(K*B)**(4/3))**(9/21)*
                     (K*H)**(2/7)/K)
            self.assertLessEqual(L, tenth)
            for x, y in permutations(range(K), 2):
                self.assertLessEqual(U[x, y]**2, (z[x].sum()-z[x, y])*
                                     (z[y].sum()-z[y, x])+1e-12)

    def test_archive(self):
        def read(name):
            with Path(__file__).with_name(name).open(newline="") as src:
                return list(csv.DictReader(src))
        roots = read("two_root_tail.csv")
        single = {(int(r["K"]), int(r["threshold"])): r
                  for r in read("row_energy_tail.csv")}
        self.assertEqual(len(roots), 2*len(CASES)*len(THRESHOLDS))
        for K, p in CASES:
            rows = [r for r in roots if int(r["K"]) == K]
            self.assertTrue(all(int(r["p"]) == p for r in rows))
            for r in rows:
                a = single[K, int(r["threshold"])]
                self.assertEqual(a["vectors"], r["vectors"])
                k, c = ("mass", "cubic") if r["stat"] == "d" else ("R_mass", "R_positive")
                np.testing.assert_allclose([float(r["mass"]), float(r["cubic"])],
                                           [float(a[k]), float(a[c])], atol=1e-13)
            A = np.array([[float(r[k]) for k in FIELDS] for r in rows])
            A = A.reshape(2, len(THRESHOLDS), len(FIELDS))
            self.assertTrue(np.all(np.diff(A, axis=1) <= 1e-13))
            self.assertTrue(np.all(A[:, :, 2] <= A[:, :, 0]+1e-13))
            self.assertTrue(np.all(A[:, :, 6] <= np.minimum(A[:, :, 2], A[:, :, 4])+1e-13))
            self.assertTrue(np.all(A[:, :, 7] <= A[:, :, 3]+1e-13))
            self.assertTrue(np.all(A[:, :, 12] <= A[:, :, 11]+1e-13))
            np.testing.assert_allclose(A[0, :, 6], A[0, :, 4])
            if K == 5:
                count, sums = calculate(K, p, workers=1)
                self.assertEqual(count, int(rows[0]["vectors"]))
                np.testing.assert_allclose(A, sums, atol=1e-13)


if __name__ == "__main__":
    unittest.main()
