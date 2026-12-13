"""Direct physical-cell, mask and matching checks at gap two."""
import csv
from itertools import permutations, product
from pathlib import Path
import unittest

import numpy as np

from crossing_cells import calculate, layout, split, weights
from denominator_twists import allowed
from direction_moment import active_forms
from kloosterman_boxes import trace
from mobius_squares import geometry, rectangle_bins


def direct(K, p, labels, forms, scale, f):
    """Build the original ordered shapes and test their 15 slots by sets."""
    per_cell = []
    for z in range(K*K):
        x, y = divmod(z, K)
        family = []
        rows = [i for i in range(K) if i != x]
        cols = [i for i in range(K) if i != y]
        for (u, v), (a, b) in product(permutations(rows, 2), permutations(cols, 2)):
            R = {z, x*K+a, u*K+y, u*K+a}
            Q = {z, x*K+b, v*K+y, v*K+b}
            ids = [int(j*labels[i]*scale % p)
                   for j, cells in zip(forms, [R | Q, R, Q]) for i in cells]
            if len(set(ids)) == 15:
                term = np.prod(f[ids])*f[scale*forms[0]*labels[z] % p]/K**2
                family.append((R | Q, term))
        per_cell.append(family)
    return per_cell


def brute(K, terms, test):
    result = np.zeros((2, 3, 3))
    big = [int(abs(sum(x[1] for x in t)) > K**(1/18)) for t in terms]
    for z, w in permutations(range(K*K), 2):
        x, y = divmod(z, K)
        a, b = divmod(w, K)
        if (x+K)*(b+K) == (a+K)*(y+K):
            continue
        same = int(x == a or y == b)
        pair = result[same, big[z]+big[w]]
        for (S, s), (T, t) in product(terms[z], terms[w]):
            factor = s*t*test[0, z, 0, w]
            pair[0] += factor
            if not S & T:
                pair[2] += factor
            if not same and S & T & {x*K+b, a*K+y}:
                pair[1] += factor
    return result


class CrossingCellTests(unittest.TestCase):
    def test_direct_signed_split(self):
        K, p = 4, 271
        cells, private, corners, _, edges, free, pins = layout(K)
        rng = np.random.default_rng(180)
        test = rng.normal(size=(1, K*K, 1, K*K))
        test += test.transpose(2, 3, 0, 1).copy()
        forms, f = active_forms(K, p)[:1], trace(p)
        x, y = np.indices((K, K)).reshape(2, -1)+K
        directions = [t for t in range(1, p) if allowed(p, K, -t*t % p, t)]
        for t in directions[::100]:
            labels = (t*y-t*t*x) % p
            val = weights(K, p, labels, forms, np.array([3]), f, cells, private, corners,
                          np.array([0]), 1)
            out = split(K, val, np.ones(1), test, edges, free, pins)
            exact = brute(K, direct(K, p, labels, forms[0], 3, f), test)
            np.testing.assert_allclose(out, exact, atol=1e-12)

    def test_by_vector_and_cell(self):
        K, p = 5, 631
        cells, private, corners, _, _, _, _ = layout(K)
        forms, f = active_forms(K, p), trace(p)
        x, y = np.indices((K, K)).reshape(2, -1)+K
        t = next(t for t in range(1, p) if allowed(p, K, -t*t % p, t))
        labels, scales = (t*y-t*t*x) % p, np.array([1, 7, p-17])
        values = weights(K, p, labels, forms, scales, f, cells, private, corners,
                         np.arange(len(forms)), len(forms))
        original = rectangle_bins(K, p, labels, forms, scales, np.zeros(p, dtype=int),
                                  f, *geometry(K), True)/K**2
        total = values.sum(axis=-1).transpose(1, 2, 3, 0).reshape(2, len(scales), -1)
        np.testing.assert_allclose(total.sum(axis=0), original, atol=1e-12)
        np.testing.assert_allclose(total[1], np.where(abs(original) > K**(1/18),
                                                     original, 0.), atol=1e-12)

    def test_matching_exponents(self):
        # A partial matching between two triples is a list of disjoint edges.
        pairs = list(product(range(3), repeat=2))
        matches = [set(e for j, e in enumerate(pairs) if mask >> j & 1)
                   for mask in range(1 << len(pairs))]
        matches = [s for s in matches if s and len({x for x, _ in s}) == len(s)
                   and len({y for _, y in s}) == len(s)]
        shape = {(0, 0), (0, 1), (0, 2), (1, 0), (2, 0), (1, 1), (2, 2)}
        loss = [34, 17, 0, 0, 0]
        worst = -1000
        for rows, cols in product(matches, repeat=2):
            contacts = {(r, c) for r, c in product(rows, cols)
                        if (r[0], c[0]) in shape and (r[1], c[1]) in shape}
            if {r for r, _ in contacts} != rows or {c for _, c in contacts} != cols:
                continue
            edges = list(rows)+list(cols)
            d = edges.count((0, 0))
            if d == 2:
                continue
            a = sum(i != 0 and j == 0 for i, j in edges)
            b = sum(i == 0 and j != 0 for i, j in edges)
            m = sum(i != 0 and j != 0 for i, j in edges)
            if a+b+d == 0:
                self.assertIn(m, (2, 4))
                self.assertEqual(rows, cols)
                continue
            cost = -24*(a+b)+loss[a+m]+loss[b+m]-48*d
            if a+b == 1 and m == 1 and not d:
                self.assertEqual(len(contacts), 1)
                (i, j), (k, l) = next(iter(contacts))
                self.assertEqual(sorted([int(i != 0)+int(k != 0),
                                         int(j != 0)+int(l != 0)]), [1, 2])
                continue
            self.assertLessEqual(cost, -14)
            worst = max(worst, cost)
        self.assertEqual(worst, -14)

    def test_archive(self):
        with Path(__file__).with_name("crossing_cells.csv").open(newline="") as src:
            data = list(csv.DictReader(src))
        with Path(__file__).with_name("anchor_tails_pairs.csv").open(newline="") as src:
            pairs = list(csv.DictReader(src))
        for K in (5, 6):
            rows = [r for r in data if int(r["K"]) == K]
            self.assertEqual([(r["lines"], int(r["large_count"])) for r in rows],
                             list(product(["separate", "common"], range(3))))
            mat = np.array([list(r.values())[5:] for r in rows], float).reshape(2, 3, 4)
            np.testing.assert_allclose(mat[:, :, 0], mat[:, :, 1:].sum(axis=2), atol=1e-16)
            np.testing.assert_array_equal(mat[1, :, 1], 0.)
            old = np.array([r["signed_x256"] for r in pairs if int(r["K"]) == K],
                           float).reshape(3, 3)
            np.testing.assert_allclose(mat[:, :, 0].sum(axis=0),
                                       [old[0, 0], 2*old[0, 1:].sum(), old[1:, 1:].sum()],
                                       atol=1e-16)
            if K == 5:
                count, result = calculate(K, 631, workers=1)
                self.assertEqual(count, int(rows[0]["vectors"]))
                np.testing.assert_allclose(result, mat[:, :, [0, 1, 3]], atol=1e-16)


if __name__ == "__main__":
    unittest.main()
