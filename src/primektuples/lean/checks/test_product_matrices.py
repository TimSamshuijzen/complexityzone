"""Cross-checks for the independent sample and the pair moment argument."""
import csv
from itertools import combinations, product
from pathlib import Path
import unittest

import numpy as np

from kloosterman_boxes import trace
from product_matrices import (arithmetic, disjoint, grouped_energies, profile,
                              repeated_mean)
from rectangle_overlaps import rectangles, selected
from selected_rectangles import split


class ProductMatricesTest(unittest.TestCase):
    def test_exact_pair_groups(self):
        for K in (3, 4):
            p, triples, _, A = arithmetic(K)
            n = len(triples)
            E = grouped_energies(triples, A, block=7)
            expected = np.zeros(8)
            no_equal = repeat = 0.
            for z, matrix in zip(triples, A):
                _, rep, off = split(matrix*A)
                code = (z == triples) @ np.array([1, 2, 4])
                for mask in range(8):
                    expected[mask] += off[(code & mask) == mask].sum()
                no_equal += off[code == 0].sum()
                repeat += rep.sum()
            np.testing.assert_allclose(E, expected/n**2, atol=1e-12)
            self.assertAlmostEqual(disjoint(E), no_equal/n**2)
            self.assertAlmostEqual(repeated_mean(A), repeat/n**2)
            _, _, C, _ = selected(K)
            self.assertAlmostEqual(E[0], np.sum(C*C)*4/K**4)

    def test_all_three_orbits(self):
        p, triples, coeff, _ = arithmetic(5, h=-2)
        for i in range(3):
            # Column order is d,e,j. The coefficient ratio is the
            # reciprocal denominator ratio or the direct scalar ratio.
            groups = {}
            for z, (u, v) in zip(triples, coeff):
                key = tuple(np.delete(z, i))
                x, a, b = map(int, groups.setdefault(key, (z[i], u, v)))
                y = int(z[i])
                t = y*pow(x, -1, p) % p if i == 2 else x*pow(y, -1, p) % p
                self.assertEqual((u, v), (a*t**(1+(i == 0)) % p,
                                          b*t**(1+(i == 1)) % p))

    def test_four_edge_cover(self):
        edges = list(combinations(range(5), 2))
        for pack in product(edges, repeat=4):
            seen = set().union(*pack)
            if all(sum(x in edge for edge in pack) >= 2 for x in seen):
                self.assertTrue(any(set(pack[0]).union(edge) == seen for edge in pack[1:]))

    def test_product_kernel_moment(self):
        # A small off-diagonal graph of collinear coefficient pairs.
        p, K = 13, 3
        t = np.arange(K, 2*K)
        f = trace(p)
        coeff = np.array(list(product(range(1, p), repeat=2)))
        u, v = coeff.T
        A = f[(u[:, None, None]*t[:, None]+v[:, None, None]*t) % p]
        B = rectangles(A).reshape(len(coeff), -1)
        gram = (4/K**4)*(B @ B.T)
        i, j = np.nonzero(((np.outer(u, v)-np.outer(v, u)) % p == 0)
                          & ~np.eye(len(coeff), dtype=bool))
        total, rep, off = split(A[i]*A[j])
        np.testing.assert_allclose(off, gram[i, j], atol=1e-12)
        self.assertAlmostEqual(np.sum(gram[i, j]**6), np.sum((total-rep)**6), places=8)

    def test_centered_row(self):
        _, _, _, A = arithmetic(4)
        g = A**2-1
        z = g.mean(axis=-1)
        other = np.roll(A, -13, axis=0)
        cross = (g*np.roll(g, -13, axis=0)).mean(axis=-1)
        np.testing.assert_allclose(((A*other)**2).mean(axis=-1)-1,
                                   z+np.roll(z, -13, axis=0)+cross, atol=1e-13)

    def test_diagonal_and_coefficient_collisions(self):
        p, z, s, A = arithmetic(8)
        _, inverse, counts = np.unique(s, axis=0, return_inverse=True, return_counts=True)
        self.assertTrue(np.any(counts > 1))
        diag = split(A*A)[2]
        n = len(z)
        direct = diag.sum()
        for i in np.flatnonzero(counts > 1):
            ids = np.flatnonzero(inverse.ravel() == i)
            for a, b in combinations(ids, 2):
                d, e, j = map(int, z[a])
                D, E, J = map(int, z[b])
                ratio = D*pow(d, -1, p) % p
                self.assertEqual(E, ratio*e % p)
                self.assertEqual(J, pow(ratio, 3, p)*j % p)
                self.assertNotEqual(d*E, D*e)
                direct += 2*split(A[a]*A[b])[2]
        np.testing.assert_allclose(direct, diag @ counts[inverse.ravel()])
        self.assertAlmostEqual(diag.sum()/n**2, grouped_energies(z, A)[7])

    def test_diagonal_expansion(self):
        _, _, _, A = arithmetic(4)
        g = A**2-1
        # The 15 proper subsets of the four positions have a leaf
        # whenever nonempty. The full subset contributes T(g).
        x, y = np.indices((4, 4))
        rows = [x.ravel(), y.ravel()]
        terms = [g[:, i[:, None], j] for i in rows for j in rows]
        result = np.zeros(len(A))
        for mask in range(16):
            indices = [i for i in range(4) if mask & (1 << i)]
            if 0 < mask < 15:
                degrees = [sum(i//2 == a for i in indices) for a in range(2)]
                degrees += [sum(i % 2 == a for i in indices) for a in range(2)]
                self.assertIn(1, degrees)
            contribution = np.prod([terms[i] for i in indices], axis=0) if indices else 1.
            result += contribution.mean(axis=(1, 2)) if indices else 1.
        np.testing.assert_allclose(result, split(A**2)[0], atol=1e-12)

    def test_archived_data(self):
        with Path(__file__).with_name("product_matrices.csv").open() as stream:
            rows = list(csv.reader(stream))[1:]
        self.assertEqual(len(rows), 7)
        for K, row in enumerate(rows, start=3):
            np.testing.assert_allclose(list(map(float, profile(K))), list(map(float, row)),
                                       atol=2e-12, rtol=1e-10)


if __name__ == "__main__":
    unittest.main()
