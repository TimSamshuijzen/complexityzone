"""Checks for the shift multiplicity, pair selection and signed-bound algebra."""
from collections import Counter, defaultdict
import csv
from itertools import permutations, product
from math import gcd
from pathlib import Path
import unittest

import numpy as np

from aligned_edges import CASES, EPS, FIELDS, TESTS, accumulate, calculate, thresholds
from kloosterman_boxes import trace


def direct(M, eps):
    """Enumerate ordered pairs independently, omitting both roots by masking."""
    K = len(M)
    G = M @ M.T/K
    d = (G @ G).diagonal()
    result = np.zeros((len(TESTS), len(FIELDS)))
    for x, y in permutations(range(K), 2):
        ix = [k for k in range(K) if k not in (x, y)]
        a, b = [G[i, ix] @ G[i, ix] for i in (x, y)]
        u = G[x, ix] @ G[y, ix]
        z = G[x, y]**2
        large = z > K**(-2/5-eps)
        band = large and z < K**(-17/60+eps)
        angle = abs(u) > K**(-3/70-eps)*np.sqrt(a*b)
        align = angle and min(a, b) > max(a, b)*K**(-1/5-eps) and z < u**2*K**(-6/5+eps)
        tests = (True, large, band, angle, align, band and align,
                 band and align and max(d[x], d[y]) <= K**(11/20+eps))
        for j, keep in enumerate(tests):
            if keep:
                result[j] += [1, z**2, abs(G[x, y])**13, z*u**2/K]
    return result


class AlignedEdgesTests(unittest.TestCase):
    def test_shift_multiplicities(self):
        K, p = 4, 257
        pairs = list(permutations(range(K, 2*K), 2))
        fibers = defaultdict(list)
        for t, (x, y), r in product(range(1, p), pairs, range(K)):
            fibers[(r-t*x) % p, (r-t*y) % p].append((t, x, y, r))
        # Count all possible differences s-r without fixing the starting r.
        changes = Counter()
        for (x, y), (a, b), h in product(pairs, pairs, range(1-K, K)):
            det = (x*b-y*a) % p
            if h == 0 or det == 0:
                continue
            t = -h*(b-a)*pow(det, -1, p) % p
            changes[t, x, y] += 1
        self.assertLessEqual(sum(changes.values()), 2*K*len(pairs)**2)
        f = trace(p)
        cols = np.arange(K, 2*K)
        left = right = 0.
        for (e, g), pre in fibers.items():
            same_shift = Counter(r for _, _, _, r in pre)
            right += (1+e+g)**2
            for t, x, y, r in pre:
                self.assertLessEqual(same_shift[r], 2*gcd(x, y))
                self.assertLessEqual(len(pre)-same_shift[r], changes[t, x, y])
                left += (1+e+g)**2/len(pre)
                for scale in (3, 5):
                    np.testing.assert_array_equal(f[scale*(cols-t*x) % p],
                                                  f[scale*(cols-r+e) % p])
                    np.testing.assert_array_equal(f[scale*(cols-t*y) % p],
                                                  f[scale*(cols-r+g) % p])
        self.assertAlmostEqual(left/right, 1., places=11)

    def test_short_complete_expansion(self):
        # At a tiny prime compare the complete shifted moment with its
        # multinomial expansion, retaining ordered slopes and offsets.
        from math import comb
        p = 7
        f = trace(p)
        grid = np.array([(a, b, x, y) for a, b in permutations(range(1, p), 2)
                         for x, y in permutations(range(p), 2)]).T
        a, b, x, y = grid
        terms = [f[a*(c+x) % p]*f[a*(c+y) % p]*f[b*(c+x) % p]*f[b*(c+y) % p]
                 for c in (0, 1)]
        u, v = terms
        direct_sum = np.sum((u+v)**16)
        expanded = sum(comb(16, i)*np.sum(u**i*v**(16-i)) for i in range(17))
        np.testing.assert_allclose(direct_sum, expanded, rtol=2e-14)
        # Equality of affine maps means equality of slope and shift.
        tags = {(a, a*x % p) for a in range(1, p) for x in range(p)}
        self.assertEqual(len(tags), p*(p-1))

    def test_ordered_pairs(self):
        for K in (4, 7, 11):
            for M in (np.eye(K), np.ones((K, K)),
                      np.random.default_rng(K).normal(size=(K, K))):
                for eps in (EPS, 0.3):
                    result = np.zeros((len(TESTS), len(FIELDS)))
                    accumulate(M, thresholds(K, eps), result, np.empty_like(M), np.empty(K))
                    result[:, 3] /= K
                    np.testing.assert_allclose(result, direct(M, eps), atol=1e-12)
                G = M @ M.T/K
                d = np.diag(G @ G)
                B = np.trace(G @ G @ G)/K
                D13 = result[0, 2]
                bound = D13**(2/13)*(16*(K*B)**(4/3))**(31/39)
                bound *= (K*np.mean(d**4))**(4/39)/K
                self.assertLessEqual(result[0, 3], bound+1e-12)
                self.assertLessEqual(result[1, 1], D13*K**((2/5+eps)*9/2)+1e-12)

    def test_archive(self):
        def read(name):
            with Path(__file__).with_name(name).open(newline="") as src:
                return list(csv.DictReader(src))
        rows = read("aligned_edges.csv")
        roots = {int(r["K"]): r for r in read("two_root_tail.csv")
                 if r["stat"] == "d" and r["threshold"] == "0"}
        gram = {int(r["K"]): r for r in read("private_row_gram.csv")}
        self.assertEqual(len(rows), len(CASES)*len(TESTS))
        for K, p in CASES:
            data = [r for r in rows if int(r["K"]) == K]
            self.assertEqual([r["test"] for r in data], list(TESTS))
            self.assertTrue(all(int(r["p"]) == p and float(r["epsilon"]) == EPS for r in data))
            A = np.array([[float(r[k]) for k in FIELDS] for r in data])
            self.assertTrue(np.all(A >= 0))
            for i, j in ((0, 1), (1, 2), (0, 3), (3, 4), (4, 5), (2, 5), (5, 6)):
                self.assertTrue(np.all(A[i]+1e-12 >= A[j]))
            self.assertAlmostEqual(A[0, 1], float(gram[K]["D"]), places=9)
            self.assertAlmostEqual(A[0, 3], float(roots[K]["mediated"]), places=10)
            self.assertEqual(data[0]["vectors"], gram[K]["vectors"])
            if K == 5:
                count, sums = calculate(K, p, workers=1)
                self.assertEqual(count, int(data[0]["vectors"]))
                np.testing.assert_allclose(A, sums, atol=1e-14)


if __name__ == "__main__":
    unittest.main()
