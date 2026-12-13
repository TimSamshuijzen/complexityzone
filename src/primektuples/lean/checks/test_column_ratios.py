"""Cross-check the shared-column bound and the critical lift counts."""
from collections import Counter
from itertools import product
from math import gcd, prod
import unittest

import numpy as np

from column_ratios import fourth_count, profile, ratios, totals
from kloosterman_boxes import rectangle, trace, units
from prime_squares import lift_counts, zero_sums
from selected_rectangles import next_prime, profile as selected_profile, split
from test_prime_steps import read


def critical_by_characters(p, interval):
    """Orthogonality on the two first-digit equations, with a shared column bound."""
    x = np.asarray(interval)[:, None]
    y = x.T
    zeta = np.exp(2j*np.pi*np.arange(p)/p)
    roots = {i*i % p: i for i in units(p)}
    other = next(k for k in range(2, p) if k not in roots)
    total = bound = 0.
    for c, t in product((1, other), units(p)):
        linear = c*(x+t*y) % p
        for a, b in product(range(p), repeat=2):
            matrix = sum(np.where(linear == r*r % p, zeta[(a*r+b*t*y*pow(r, -1, p)) % p], 0.)
                         for r in units(p))
            if np.max(abs(matrix.imag)) > 1e-12:
                raise ArithmeticError("Expected real matrix")
            gram = matrix.real.T @ matrix.real / x.size
            total += rectangle(matrix.real)**4
            bound += gram**8
    return total/p**2, np.mean((bound/p**2)**.25)**4


def radial(p, xs, A, B):
    """Count the critical choices at the two scaled arguments A,B."""
    roots = {i*i % p: i for i in units(p)}
    other = next(k for k in range(2, p) if k not in roots)
    total = 0
    for c in (1, other):
        terms = []
        for x, a in product(xs, (A, B)):
            r = roots.get(c*(x+a) % p)
            if r is None:
                break
            terms.append((r, a*pow(r, -1, p) % p))
        else:
            total += zero_sums(terms, p, p)
    return total


class ColumnRatioTests(unittest.TestCase):
    def test_fourth_count_exact(self):
        for p in (3, 5, 7):
            arr = np.zeros((p*p, p), dtype=int)
            terms = [(0, 0), (1, 0), (-1, 0), (1, 1), (-1, -1), (1, 1), (-1, -1)]
            for a, b in terms:
                arr[a, b] += 1
            count = sum(sum(a for a, _ in xs) % (p*p) == 0 and
                        sum(b for _, b in xs) % p == 0 for xs in product(terms, repeat=4))
            self.assertEqual(fourth_count(arr), count)

    def test_critical_by_characters(self):
        for p, I in [(3, [0, 1, 2]), (5, [3, 4, 5]), (7, [-2, -1, 0, 1]), (11, [4, 5, 6, 7])]:
            E, L = totals(p, I)
            actual, bound = critical_by_characters(p, I)
            self.assertAlmostEqual(actual, E/len(I)**16, places=8)
            self.assertLessEqual(actual, bound+1e-10)
            self.assertLessEqual(L, E)
            q = p*p
            f = trace(q)
            t = np.array(I)
            moment = sum(rectangle(f[(u*t[:, None]+v*t) % q])**4
                         for u, v in product(units(q), repeat=2))
            self.assertAlmostEqual(moment, p*p*(p*L-E)/(2*len(I)**16), places=7)

    def test_common_columns_radial(self):
        self.assertEqual(radial(13, [1]*6+[2, 3], 4, 5), 24)
        hits = 0
        for p in (7, 11, 13, 17):
            for xs in ([1]*8, [1]*6+[2, 3], [0, 1, 1, 1, 2, 2, 3, 3]):
                for y, z in [(1, 2), (2, 1), (2+p, 3+p), (4, 5)]:
                    pairs = list(product(xs, (y, z)))
                    expected = lift_counts(p, pairs)[0]
                    counted = sum(radial(p, xs, t*y % p, t*z % p) for t in units(p))
                    self.assertEqual(expected, counted)
                    if len(set(xs)) > 1:
                        hits += counted
        self.assertGreater(hits, 0)

    def test_lattice_spacing(self):
        for m in (5, 7, 15, 21, 35, 77):
            for r in units(m):
                d = min(max(h, min(r*h % m, -r*h % m)) for h in range(1, m+1))
                for P in (2, 5, 9, m+2):
                    for left in (-m-2, 0, m//2):
                        n = sum((z-r*y) % m == 0 for y, z in
                                product(range(left, left+P), repeat=2))
                        if n >= 2:
                            self.assertLess(d, P)
                            self.assertLessEqual(n, 2*P/d+8*P*P/m+1e-12)

    def test_ratio_weights(self):
        for m in (7, 13, 35, 77, 143):
            for P in (4, 8, 15):
                xs = range(-3, P-3)
                counts = ratios(xs, m)
                pairs = [(y, z) for y, z in product(xs, repeat=2) if gcd(y*z, m) == 1]
                self.assertEqual(sum(counts.values()), len(pairs))
                energy = sum(n*n for n in counts.values())
                self.assertEqual(energy, sum((y*b-z*a) % m == 0 for (y, z), (a, b) in
                                             product(pairs, repeat=2)))
                self.assertLessEqual(sum(n*(r+1) for r, n in counts.items())**4,
                                     len(pairs)**2*energy*sum((r+1)**4 for r in counts))

    def test_prime_even_patterns(self):
        for p in (3, 5):
            for r in units(p)[1:]:
                count = 0
                for pairs in product(list(product(units(p), repeat=2)), repeat=4):
                    forms = Counter((u, v*b % p) for u, v in pairs for b in (1, r))
                    if any(n % 2 for n in forms.values()):
                        continue
                    count += 1
                    for i, (u, v) in enumerate(pairs):
                        self.assertTrue(any(j != i and u == a and v in (b, r*b % p)
                                            for j, (a, b) in enumerate(pairs)))
                self.assertGreater(count, 0)
                self.assertLessEqual(count, 12*p**4)

    def test_common_column_crt(self):
        # The independent x coordinates share a column pair. Complete the
        # two coefficient sums directly and compare with the local factors.
        for q, a, b in ((45, 9, 5), (175, 25, 7), (225, 9, 25)):
            tables = {k: trace(k) for k in (q, a, b)}
            for y, z in [(1, 2), (1, 6), (0, 2), (3, 7)]:
                def pair_moment(k):
                    u = np.asarray(units(k))
                    gram = sum(tables[k][(u[:, None]*x+u*y) % k] *
                               tables[k][(u[:, None]*x+u*z) % k] for x in (1, 2))/2
                    return np.sum(gram**8)
                def correlation(k, xs):
                    u = np.asarray(units(k))
                    return np.sum(prod(tables[k][(u[:, None]*x+u*w) % k]
                                       for x, w in product(xs, (y, z))))
                moment = pair_moment(q)
                factored = sum(correlation(a, xs)*correlation(b, xs)
                               for xs in product((1, 2), repeat=8))/256
                self.assertAlmostEqual(moment, factored, delta=1e-8*max(1., abs(moment)))

    def test_signed_distinct_rectangles(self):
        for P in (2, 3, 5):
            f = trace(17)
            for u, v in [(1, 3), (2, 7), (4, 8)]:
                t = np.arange(P, 2*P)
                matrix = f[(u*t[:, None]+v*t) % 17]
                expected = [0., 0.]
                for a, b, y, z in product(range(P), repeat=4):
                    expected[int(a != b and y != z)] += (matrix[a, y]*matrix[a, z]
                                                          * matrix[b, y]*matrix[b, z]/P**4)
                total, repeated, off = split(matrix)
                np.testing.assert_allclose([total, repeated, off], [sum(expected), *expected],
                                           atol=1e-12)

    def test_selected_archive(self):
        previous = {row["q"]: row for row in read("kloosterman_boxes")}
        data = read("selected_rectangles")
        self.assertEqual(len(data), 12)
        for row in data:
            K, q = int(row["K"]), int(row["q"])
            self.assertEqual(next_prime(K**4), q)
            self.assertAlmostEqual(float(row["mean_repeated"])+float(row["mean_distinct"]),
                                   float(row["mean_T"]), places=10)
            if str(q) in previous:
                self.assertEqual(row["triples"], previous[str(q)]["triples"])
                self.assertAlmostEqual(float(row["mean_fourth"]),
                                       float(previous[str(q)]["selected_fourth_mean"]), places=9)
                self.assertEqual(list(row.values()), list(map(str, selected_profile(K, block=113))))

    def test_archive(self):
        previous = {row["p"]: row for row in read("prime_squares")}
        data = read("column_ratios")
        self.assertEqual(len(data), 11)
        for row in data:
            p, P = int(row["p"]), int(row["P"])
            E, L = int(row["critical"]), int(row["lifted"])
            self.assertTrue(0 < L <= E <= p*L)
            self.assertAlmostEqual((p*L-E)/(2*P**16), float(row["fourth_over_p2"]), places=9)
            if row["p"] in previous:
                self.assertEqual(row["fourth_over_p2"], previous[row["p"]]["fourth_over_p2"])
            if p <= 17:
                self.assertEqual(list(row.values()), list(map(str, profile(p))))
