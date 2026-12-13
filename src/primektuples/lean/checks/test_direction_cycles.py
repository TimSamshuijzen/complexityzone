"""Direct checks of projective cycles, averaging on fractions and moment exchange."""
from itertools import permutations, product
from math import gcd, isqrt
from pathlib import Path
import unittest

import numpy as np

from direction_cycles import add_cycle, cycle_table, partners, quadratic
from direction_moment import moment
from kloosterman_boxes import trace
from mobius_squares import archived
from partial_triples import masks
from scalar_ratios import powers


class DirectionCycleTests(unittest.TestCase):
    def test_projective_directions(self):
        # Directly invert each ratio, including zero and infinite partners.
        p, K = 631, 5
        g = powers(p)
        chi = quadratic(p, g)
        root = int(g[(p-1)//3])
        self.assertEqual(set(map(int, np.flatnonzero(chi == 1))),
                         {i*i % p for i in range(1, p)})
        cases = set()
        for t in range(1, p):
            bits = partners(p, K, t, root, chi)
            self.assertTrue(np.all(np.diag(bits) == -1))
            for i, j in [(0, 1), (12, 21), (23, 8)]:
                x, y = K+i//K, K+i % K
                u, v = K+j//K, K+j % K
                a = (y-x*t) % p
                if not a:
                    self.assertEqual(bits[i, j], 7)
                    continue
                m = (v-u*t)*pow(a, -1, p) % p
                expected = 0
                for pos in range(3):
                    r = m*root**pos % p
                    if (u-x*r) % p == 0:
                        cases.add("infinity")
                        continue
                    w = (v-y*r)*pow(u-x*r, -1, p) % p
                    if w == 0:
                        cases.add("zero")
                    if chi[w] == chi[t]:
                        expected += 1 << pos
                self.assertEqual(bits[i, j], expected)
                cases.add(expected)
        self.assertTrue({1, 3, 5, 7, "zero", "infinity"} <= cases)

    def test_rotation(self):
        # One asymmetric entry avoids relying on the reversal symmetry of the Gram matrix.
        p, K = 631, 5
        g = powers(p)
        test, occ = masks(K, p, g)
        band = (occ-test)//3
        n = len(band)
        root = int(g[(p-1)//3])
        log = {int(x): i % n for i, x in enumerate(g)}
        labels = np.zeros(2, dtype=int)
        gram = np.array([[0., 1.], [0., 0.]])
        for mask in [1, 3, 5, 7]:
            bits = np.array([[-1, mask], [-1, -1]])
            for j in range(n):
                sums = np.zeros((4, 8, 3))
                edges = np.zeros((4, 8, 2))
                labels[1] = j
                add_cycle(sums, edges, K, labels, gram, band, occ, bits)
                expected = np.zeros_like(sums)
                for pos in range(3):
                    base = int(g[j])*pow(root, -pos, p) % p
                    code = sum(1 << ((pos+i) % 3) for i in range(3) if (mask >> i) & 1)
                    expected[occ[j], code, pos] = band[log[base]]
                np.testing.assert_array_equal(sums, expected)
                self.assertAlmostEqual(edges.sum(), test[j]/3)
                for within in [0, 1]:
                    change = sum(band[log[int(g[j])*root**i % p]]-band[j]
                                 for i in (1, 2) if (mask >> i) & 1 == within)
                    self.assertAlmostEqual(edges[:, :, within].sum(), change/3)

    def test_fraction_average(self):
        for K, C in archived():
            p = len(C)
            if p % 6 != 1:
                continue
            g = powers(p)
            test, occ = masks(K, p, g)
            band = (occ-test)//3
            J = isqrt(p)//2
            fractions = [s*m*pow(n, -1, p) % p for m in range(1, J+1)
                         for n in range(1, J+1) if max(m, n) > K and gcd(m, n) == 1
                         for s in (-1, 1)]
            self.assertEqual(len(fractions), len(set(fractions)))
            self.assertEqual(set(fractions), {int(x) for i, x in enumerate(g)
                                             if band[i % len(band)]})

    def test_mask_law_and_transposition(self):
        # The second pair realizes xy'/(x'y) = zeta in the field.
        p, K = 631, 5
        g = powers(p)
        chi = quadratic(p, g)
        root = int(g[(p-1)//3])
        test, occ = masks(K, p, g)
        band = (occ-test)//3
        log = {int(x): i % len(band) for i, x in enumerate(g)}
        fractions = [a for a, j in log.items() if band[j]]
        f = trace(p)
        for x, y, u, v in [(5, 5, 5, 6), (5, 6, 7, 9)]:
            exceptional = (x*v-y*u*root) % p == 0
            self.assertEqual(exceptional, y == 6)
            c = 2
            weight = np.array([f[t*(y-x*t) % p]*f[c*t*(v-u*t) % p] for t in range(p)])
            signs = set()
            cycles = []
            for a in fractions:
                triple = []
                for i in range(3):
                    r = a*root**i*pow(c, -1, p) % p
                    den = (u-r*x) % p
                    triple.append((v-r*y)*pow(den, -1, p) % p if den else 0)
                sign = tuple(chi[triple])
                if 0 not in sign:
                    signs.add(sign)
                cycles.append(triple)
            self.assertEqual(len(signs), 4 if exceptional else 8)
            if exceptional:
                self.assertEqual({a*b*c0 for a, b, c0 in signs}, {chi[x*y % p]})
            for parity in (1, -1):
                for center in (0., weight[chi == parity].mean()):
                    masked = (weight-center)*(chi == parity)
                    direct = 0.
                    for t in range(1, p):
                        den = (y-x*t) % p
                        num = c*(v-u*t) % p
                        if den and num:
                            direct += masked[t]*test[log[num*pow(den, -1, p) % p]]
                    shifted = sum(masked[b]+masked[d]-2*masked[a] for a, b, d in cycles)
                    self.assertAlmostEqual(direct, shifted, places=11)

    def test_moment_exchange(self):
        # An asymmetric real function of projective slope on F_3^2, zero at the origin.
        points = list(product(range(3), repeat=2))

        def f(x, y):
            return (1, -2, 3)[x*y % 3] if y else (-1 if x else 0)

        values = np.array([[f((x+a) % 3, (y+b) % 3) for x, y in points]
                           for a, b in points], dtype=np.int64)

        def moment(s, t):
            h = np.indices((len(points),)*s).reshape(s, -1)
            total = np.ones((h.shape[1], len(points)), dtype=np.int64)
            for i in h:
                total *= values[i]
            return int((total.sum(axis=1)**t).sum())

        for s, t in [(2, 4), (4, 6)]:
            self.assertEqual(moment(s, t), moment(t, s))

    def test_shifted_boxes(self):
        p, X, H = 631, 12, 5

        def lift(x, y):
            return x*pow(y, -1, p) % p if y % p else 0

        target = sum(lift(x, y) for x, y in product(range(1, X+1), repeat=2))
        for a in range(1, X//H+1):
            u = pow(a, -1, p)
            for h, k in product(range(1, H+1), repeat=2):
                direct = sum(lift(u*x+h, u*y+k) for x, y in product(range(-X, X+1), repeat=2)
                             if 1 <= x+a*h <= X and 1 <= y+a*k <= X)
                self.assertEqual(direct, target)

    def test_free_private_coordinates(self):
        # Match identical singleton polynomials across the two unknown shapes.
        # Every unpaired occurrence has to match the given pair, so it is pinned.
        p, K = 631, 4

        def shapes(x, y, forms, offset):
            s, t, r = forms
            for rows in permutations([i for i in range(K, 2*K) if i != x], 2):
                for cols in permutations([j for j in range(K, 2*K) if j != y], 2):
                    slots = {}
                    for a, j in enumerate((t, r)):
                        X, Y = rows[a], cols[a]
                        i, k = offset+a, offset+2+a
                        slots[j*x % p, j*y % p] = (-1, -1)
                        for u in (s, j):
                            slots[u*X % p, u*y % p] = (i, -1)
                            slots[u*x % p, u*Y % p] = (-1, k)
                            slots[u*X % p, u*Y % p] = (i, k)
                    if len(slots) == 14 and (s*x % p, s*y % p) not in slots:
                        yield slots

        def free(a, b):
            components = list(range(9))  # -1 is the fixed component
            for key in a.keys() | b.keys():
                for i, j in zip(a.get(key, (-1, -1)), b.get(key, (-1, -1))):
                    u, v = components[i], components[j]
                    if u != v:
                        components = [u if w == v else w for w in components]
            return len(set(components))-1

        f = (2, 5, 8)
        first = list(shapes(4, 5, f, 0))
        for x, y in ((5, 4), (4, 4), (6, 7), (4, 5)):
            for h in (f, (2, 8, 5), (1, 2, 3)):
                peak = max(free(a, b) for a, b in product(first, shapes(x, y, h, 4)))
                if (x, y) != (4, 5):
                    self.assertLessEqual(peak, 2)
                elif f == h:
                    self.assertEqual(peak, 4)

    def test_second_moment(self):
        table = np.loadtxt(Path(__file__).with_name("direction_moment.csv"),
                           delimiter=",", skiprows=1)
        self.assertEqual(table.shape, (2, 7))
        np.testing.assert_allclose(table[:, 3], table[:, 4:].sum(axis=1), rtol=1e-12)
        np.testing.assert_allclose(table[0], moment(5, 631), atol=1e-21, rtol=1e-9)
        # Compare the square-of-entries formula with explicitly listing all sample pairs.
        mass = np.array([[.2, .3], [.1, .4]])
        amp = np.array([[[1., -2., 4.], [3., 1., -3.]], [[2., -2., 3.], [-1., 3., 2.]]])
        mask = np.array([[[0., -1., 2.], [-1., 0., 1.], [2., 1., 0.]],
                         [[0., 1., -1.], [1., 0., 1.], [-1., 1., 0.]]])
        direct = np.zeros(3)
        for t, u, i, j in product(range(2), repeat=4):
            a = mass[t, i]*np.outer(amp[t, i], amp[t, i])*mask[t]
            b = mass[u, j]*np.outer(amp[u, j], amp[u, j])*mask[u]
            direct[2 if t != u else int(i != j)] += np.sum(a*b)
        blocks = np.zeros((3, 3))
        same = diag = 0.
        for m, a, h in zip(mass, amp, mask):
            subtotal = (a.T @ (m[:, None]*a))*h
            blocks += subtotal
            same += np.sum(subtotal**2)
            v = m[:, None]*a**2
            diag += np.sum((v.T @ v)*h**2)
        np.testing.assert_allclose(direct, [diag, same-diag, np.sum(blocks**2)-same])

    def test_archive(self):
        table = np.loadtxt(Path(__file__).with_name("direction_cycles_classes.csv"),
                           delimiter=",", skiprows=1)
        old = np.loadtxt(Path(__file__).with_name("partial_triples_by_det.csv"),
                         delimiter=",", skiprows=1)
        self.assertEqual(table.shape, (27, 10))
        np.testing.assert_allclose(table[:, 5], table[:, 6], atol=1e-16)
        np.testing.assert_allclose(table[:, 7]+table[:, 8], table[:, 9], atol=1e-16)
        np.testing.assert_allclose(table[:, 4:7] @ [-2., 1., 1.]/3, table[:, 9], atol=1e-16)
        np.testing.assert_array_equal(table[table[:, 2] == 3, 9], 0.)
        np.testing.assert_array_equal(table[table[:, 3] == 1, 7], 0.)
        np.testing.assert_array_equal(table[table[:, 3] == 3, 8], 0.)
        for k in (5, 6, 8):
            part = table[table[:, 0] == k]
            actual = [part[part[:, 2] == r, 9].sum() for r in (1, 2)]
            target = old[(old[:, 0] == k) & (old[:, 3] != 0), 4:6].sum(axis=0)
            np.testing.assert_allclose(actual, target, atol=1e-16)
        small = list(cycle_table(5, dict(archived())[5]))
        np.testing.assert_allclose(small, table[table[:, 0] == 5], atol=1e-16)


if __name__ == "__main__":
    unittest.main()
