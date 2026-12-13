"""Independent checks for one common private row and the six-cycle moment."""
import csv
from itertools import permutations, product
from pathlib import Path
import unittest

import numpy as np

from crossing_cells import weights
from denominator_twists import allowed
from direction_moment import active_forms
from kloosterman_boxes import trace
from private_row import calculate, contract, layout
from private_row_gram import calculate as gram_calculate, metrics


def direct(K, p, labels, forms, scale, f, z):
    """Sum the ordered clean shapes at one cell, retaining their row and column sets."""
    x, y = divmod(z, K)
    grouped = {}
    for (u, v), (a, b) in product(permutations(set(range(K))-{x}, 2),
                                  permutations(set(range(K))-{y}, 2)):
        R, Q = {z, x*K+a, u*K+y, u*K+a}, {z, x*K+b, v*K+y, v*K+b}
        slots = [scale*j*labels[h] % p
                 for j, cells in zip(forms, [R | Q, R, Q]) for h in cells]
        if len(set(slots)) != 15:
            continue
        key = (frozenset([x, u, v]), frozenset([y, a, b]))
        w = np.prod(f[slots])*f[scale*forms[0]*labels[z] % p]/K**2
        grouped[key] = grouped.get(key, 0.)+w
    return grouped


class PrivateRowTests(unittest.TestCase):
    def test_exact_geometry(self):
        for K in (6, 7):
            cells, _, corners, triples, edges, index = layout(K)
            count = K-2
            expected = count*(count-1)*(count-2)*count*(count-1)*(count-2)*(count-3)//4
            self.assertEqual(index.shape, (len(edges), expected, 3))
            for z in range(K*K):
                for i, (a, b) in enumerate(corners):
                    x, y = divmod(z, K)
                    r, c = divmod(i//2, triples.shape[1])
                    self.assertEqual({x, cells[z, a, 2]//K, cells[z, b, 2]//K}, set(triples[x, r]))
                    self.assertEqual({y, cells[z, a, 2] % K, cells[z, b, 2] % K}, set(triples[y, c]))
            for e in [0, len(edges)//2, len(edges)-1]:
                z, w = edges[e]
                x, y = divmod(z, K)
                u, v = divmod(w, K)
                want = set()
                for i, (r, c) in enumerate(product(triples[x], triples[y])):
                    for j, (s, d) in enumerate(product(triples[u], triples[v])):
                        common = set(r) & set(s)
                        if len(common) == 1 and x not in common and u not in common and not set(c) & set(d):
                            want.add((i, j, common.pop()))
                self.assertEqual(set(map(tuple, index[e])), want)
                self.assertEqual(len(want), expected)

    def test_signed_contraction(self):
        K, p = 6, 1297
        cells, private, corners, _, edges, index = layout(K)
        forms, f = active_forms(K, p)[:2], trace(p)
        x, y = np.indices((K, K)).reshape(2, -1)+K
        t = next(t for t in range(1, p) if allowed(p, K, -t*t % p, t))
        labels = (t*y-t*t*x) % p
        scale, mass = np.array([3, p-7]), np.array([.3, .7])
        val = weights(K, p, labels, forms, scale, f, cells, private, corners, np.arange(2), 2)
        test = np.random.default_rng(99).normal(size=(2, K*K, 2, K*K))
        test += test.transpose(2, 3, 0, 1).copy()
        actual = contract(K, val, mass, test, edges[:2], index[:2])
        signed = np.zeros((2, 3, K))
        for z, w in edges[:2]:
            for l, gamma in enumerate(scale):
                for a, b in product(range(2), repeat=2):
                    A = direct(K, p, labels, forms[a], gamma, f, z)
                    B = direct(K, p, labels, forms[b], gamma, f, w)
                    k = sum(int(abs(sum(u.values())) > K**(1/18)) for u in (A, B))
                    for ((r, c), u), ((s, d), v) in product(A.items(), B.items()):
                        h = r & s
                        if len(h) == 1 and z//K not in h and w//K not in h and not c & d:
                            signed[l, k, next(iter(h))] += 2*mass[l]*test[a, z, b, w]*u*v
        np.testing.assert_allclose(actual[:, :, 0], signed.sum(axis=0), atol=1e-12)
        np.testing.assert_allclose(actual[:, :, 1], abs(signed).sum(axis=0), atol=1e-12)

    def test_gram_and_cycle(self):
        K, p = 5, 631
        forms, f = active_forms(K, p)[:2], trace(p)
        labels = np.arange(1, K*K+1)
        got = metrics(K, p, labels, forms, np.array([3]), f)[0]
        rows = []
        C = []
        for s, t, r in forms:
            for j in (t, r):
                m = (f[3*s*labels % p]*f[3*j*labels % p]).reshape(K, K)
                g = m @ m.T/K
                h = g-np.diag(g.diagonal())
                B = np.trace(g @ g @ g)/K
                cycle = np.einsum("ab,cb,cd,ed,ef,af->", m, m, m, m, m, m)/K**4
                self.assertAlmostEqual(B, cycle)
                d = np.diag(g @ g)
                rows.append([B, B*B, (h**4).sum(), np.mean(d**3)])
                strips = np.array([m[:, y]*h[x] for x in range(K) for y in range(K)])
                C.append(strips.T @ strips/K**2)
        v = np.mean(rows, axis=0)
        norm = np.linalg.norm(np.mean(C, axis=0))
        np.testing.assert_allclose(got, [*v, norm**2, v[0]*norm], atol=1e-12)

    def test_archives(self):
        with Path(__file__).with_name("private_row.csv").open(newline="") as src:
            data = list(csv.DictReader(src))
        for K in (6, 7):
            rows = [r for r in data if int(r["K"]) == K]
            self.assertEqual([(int(r["large_count"]), int(r["X"])) for r in rows],
                             list(product(range(3), range(K, 2*K))))
            mat = np.array([list(r.values())[7:] for r in rows], float).reshape(3, K, 2)
            self.assertTrue(np.all(abs(mat[:, :, 0]) <= mat[:, :, 1]))
            if K == 6:
                count, edges, patterns, result = calculate(K, 1297)
                self.assertEqual((count, edges, patterns), (11, 435, 144))
                np.testing.assert_allclose(mat, result, atol=1e-16)
        gram = np.loadtxt(Path(__file__).with_name("private_row_gram.csv"),
                          delimiter=",", skiprows=1)
        self.assertTrue(np.all(gram[:, 4] >= gram[:, 9]))
        self.assertTrue(np.all(gram[:, 9] >= gram[:, 3]**2))
        self.assertTrue(np.all(gram[:, 11] < gram[:, 0]**(3/5)))
        np.testing.assert_array_equal(gram[:, 10], 0.)
        np.testing.assert_allclose(gram[0, 3:], gram_calculate(5, 631, workers=1)[1])


if __name__ == "__main__":
    unittest.main()
