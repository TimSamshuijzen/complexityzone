"""Direct checks of the anchor to private row sum and its reduced product."""
import csv
from itertools import product
from pathlib import Path
import unittest

import numpy as np

from anchor_pin import CLASSES
from anchor_pin_cycles import calculate as cycles, metrics
from anchor_pin_product import STAGES, calculate as reduced, pinned
from crossing_cells import weights
from denominator_twists import allowed
from direction_moment import active_forms
from kloosterman_boxes import trace
from private_row import calculate, contract, layout
from test_private_row import direct


def example():
    K, p = 6, 1297
    forms, f = active_forms(K, p)[:2], trace(p)
    x, y = np.indices((K, K)).reshape(2, -1)+K
    t = next(t for t in range(1, p) if allowed(p, K, -t*t % p, t))
    return K, p, (t*y-t*t*x) % p, forms, np.array([3, p-7]), f


class AnchorPinTests(unittest.TestCase):
    def test_geometry(self):
        for K in (6, 7):
            _, _, _, triples, edges, index = layout(K, anchor_pin=True)
            for e in [0, len(edges)//2, len(edges)-1]:
                z, w = edges[e]
                x, y = divmod(z, K)
                u, v = divmod(w, K)
                want = set()
                for i, (r, c) in enumerate(product(triples[x], triples[y])):
                    for j, (s, d) in enumerate(product(triples[u], triples[v])):
                        if set(c).isdisjoint(d) and set(r) & set(s) in ({x}, {u}):
                            want.add((i, j, next(iter(set(r) & set(s)))))
                self.assertEqual(len(want), len(index[e]))
                self.assertEqual(set(map(tuple, index[e])), want)

    def test_signed_contraction(self):
        K, p, labels, forms, scale, f = example()
        cells, private, corners, _, edges, index = layout(K, anchor_pin=True)
        mass = np.array([.3, .7])
        val = weights(K, p, labels, forms, scale, f, cells, private, corners, np.arange(2), 2)
        test = np.random.default_rng(72).normal(size=(2, K*K, 2, K*K))
        test += test.transpose(2, 3, 0, 1).copy()
        got = contract(K, val, mass, test, edges[:2], index[:2], True)
        signed = np.zeros((2, 4, K))
        for z, w in edges[:2]:
            for l, gamma in enumerate(scale):
                for a, b in product(range(2), repeat=2):
                    A = direct(K, p, labels, forms[a], gamma, f, z)
                    B = direct(K, p, labels, forms[b], gamma, f, w)
                    i, j = [int(abs(sum(h.values())) > K**(1/18)) for h in (A, B)]
                    for ((r, c), u), ((s, d), v) in product(A.items(), B.items()):
                        if c & d or r & s not in ({z//K}, {w//K}):
                            continue
                        X = next(iter(r & s))
                        k = i+2*j if X == z//K else j+2*i
                        signed[l, k, X] += 2*mass[l]*test[a, z, b, w]*u*v
        np.testing.assert_allclose(got[:, :, 0], signed.sum(axis=0), atol=1e-12)
        np.testing.assert_allclose(got[:, :, 1], abs(signed).sum(axis=0), atol=1e-12)

    def test_reduced_product(self):
        K, p, labels, forms, scale, f = example()
        cells, private, corners, _, _, _ = layout(K, anchor_pin=True)
        left = weights(K, p, labels, forms, scale, f, cells, private, corners,
                       np.arange(2), 2, threshold_power=.74, totals_only=True)
        right = pinned(K, p, labels, forms, scale, f, np.arange(2), 2)
        for l, gamma in enumerate(scale):
            for b, (s, t, r) in enumerate(forms):
                for z in (0, 9, 17):
                    total = sum(direct(K, p, labels, forms[b], gamma, f, z).values())
                    want = np.zeros(2)
                    want[int(abs(total) > K**.74)] = total
                    np.testing.assert_allclose(left[z, :, l, b, 0], want, atol=1e-12)
                    a, y = divmod(z, K)
                    M = [(f[gamma*s*labels % p]*f[gamma*j*labels % p]).reshape(K, K)
                         for j in (t, r)]
                    for x in set(range(K))-{a}:
                        expected = np.zeros(4)
                        for m, n in (M, M[::-1]):
                            g = abs(m[a] @ m[x]/K)
                            strip = sum(m[a, y]*m[x, y]*m[a, c]*m[x, c]
                                        for c in range(K) if c != y)/K
                            V = sum(n[a, y]*n[u, y]*n[a, v]*n[u, v]
                                    for u, v in product(range(K), repeat=2)
                                    if u != a and v != y)/K
                            keep = np.logical_and.accumulate([True, abs(V) > K**.28,
                                                              g > K**(-.41), g < K**(-.12)])
                            expected += keep*strip*V
                        np.testing.assert_allclose(right[x, z, :, l, b], expected, atol=1e-12)

    def test_rooted_cycles(self):
        K, p, labels, forms, scale, f = example()
        got = metrics(K, p, labels, forms, scale, f)
        for gamma, actual in zip(scale, got):
            D, C, Z = np.ones(K), np.ones(K), np.eye(K)
            for s, t, r in forms:
                for j in (t, r):
                    m = (f[gamma*s*labels % p]*f[gamma*j*labels % p]).reshape(K, K)
                    g = m @ m.T/K
                    d = (g @ g).diagonal()
                    c = np.einsum("xy,ay,az,bz,bw,xw->x", m, m, m, m, m, m)/K**3
                    np.testing.assert_allclose(c, (g @ g @ g).diagonal(), atol=1e-12)
                    D += d/K**4
                    C += c/K**4
                    Z += g**2/K**4
            np.testing.assert_allclose(actual, [D.mean(), C.mean(), np.mean(C**2),
                                                np.mean(C*np.sqrt(D))])
            np.testing.assert_allclose(Z.sum(axis=1), D)
            self.assertLessEqual(np.mean(C*D)**2, D.mean()*(C @ Z @ C)/K+1e-12)

    def test_cycle_archive(self):
        with Path(__file__).with_name("anchor_pin_cycles.csv").open(newline="") as src:
            data = list(csv.DictReader(src))
        with Path(__file__).with_name("private_row_gram.csv").open(newline="") as src:
            previous = list(csv.DictReader(src))
        self.assertEqual(len(data), len(previous))
        for row, old in zip(data, previous):
            K, n = int(row["K"]), int(row["vectors"])
            self.assertEqual(row["K"], old["K"])
            self.assertAlmostEqual(float(row["max_B"]), float(old["max_B"]))
            self.assertAlmostEqual(float(row["B"]), 1+2*n*float(old["B"])/K**4)
            self.assertLessEqual(float(row["alignment"]), 1+1e-12)
            self.assertGreaterEqual(float(row["Q"]), float(row["B"])**2)
            if K == 5:
                count, got = cycles(K, int(row["p"]))
                self.assertEqual(count, n)
                np.testing.assert_allclose(got, np.array(list(row.values())[3:], float), atol=1e-13)

    def test_archives(self):
        for name in ("anchor_pin", "anchor_pin_product"):
            with Path(__file__).with_name(name+".csv").open(newline="") as src:
                data = list(csv.DictReader(src))
            for K in (6, 7):
                rows = [r for r in data if int(r["K"]) == K]
                mat = np.array([[r["signed_x256"], r["abs_sample_x256"]] for r in rows], float)
                self.assertTrue(np.all(abs(mat[:, 0]) <= mat[:, 1]+1e-19))
                if name == "anchor_pin":
                    self.assertEqual([(r["large_side"], int(r["X"])) for r in rows],
                                     list(product(CLASSES, range(K, 2*K))))
                    if K == 6:
                        n, e, h, got = calculate(K, 1297, anchor_pin=True)
                        self.assertEqual((n, e, h), (11, 435, 144))
                        np.testing.assert_allclose(mat, got.reshape(-1, 2), atol=1e-18)
                else:
                    self.assertEqual(tuple(r["stage"] for r in rows), STAGES)
                    if K == 6:
                        n, got = reduced(K, 1297)
                        self.assertEqual(n, 11)
                        np.testing.assert_allclose(mat, got, atol=1e-18)


if __name__ == "__main__":
    unittest.main()
