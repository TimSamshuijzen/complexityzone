"""Direct checks of fourfold relations and the row estimates."""
import csv
from fractions import Fraction as Q
from functools import lru_cache
import io
from itertools import combinations, product
from math import prod
from pathlib import Path
import unittest

import numpy as np

from fourfold_relations import (compress, contributions, dependent, fractions,
                                output, read, short_relation, valuations)


def rank(rows):
    a = [list(map(int, row)) for row in rows]
    if not a:
        return 0
    pivot = next((i for i, t in enumerate(a[0]) if t), None)
    if pivot is None:
        return rank(a[1:])
    return 1+rank([[a[0][pivot]*t[p]-t[pivot]*a[0][p] for p in range(len(t))]
                   for t in a[1:]])


def literal(rows, p):
    """Unfold all four reciprocals. Test the modular relation in the field."""
    support = {}
    for u, v, _, j, _ in rows:
        support.setdefault(j, set()).update((u, v))
    table = np.zeros((5, 2, 2, 7))

    @lru_cache(None)
    def categories(pairs):
        def vector(n):
            line = []
            for prime in (2, 3, 5, 7, 11, 13, 17):
                z = 0
                while n % prime == 0:
                    n //= prime
                    z += 1
                line.append(z)
            return np.array(line)
        rational = rank([vector(u)-vector(v) for u, v in pairs]) < 4
        g = [u*pow(v, -1, p) % p for u, v in pairs]
        modular = any(pow(prod(pow(x, e, p) for x, e in zip(g, exps)), 6, p) == 1
                      for exps in product((-1, 0, 1), repeat=4) if sum(map(abs, exps)) > 1)
        return int(rational), int(modular)

    for t in product(rows, repeat=4):
        sets = [support[r[3]] for r in t]
        if sets[0] & sets[1] or sets[2] & sets[3]:
            continue
        full = int(all(not (a & b) for a, b in combinations(sets, 2)))
        q, m = categories(tuple(sorted(tuple(sorted(r[:2])) for r in t)))
        k = sum(r[2] == 1 for r in t)
        w = prod(r[-1] for r in t)
        table[k, q, m] += (full, 3, w*full, 3*w, (3-full)*w,
                           full*abs(w), (3-full)*abs(w))
    return table


class FourfoldTests(unittest.TestCase):
    def test_literal(self):
        band, data = read()
        p = 1297
        rows = fractions(6, p, band, 1.e9*data["distinct"])
        sample = {(1, 7), (7, 8), (1, 12), (2, 11), (4, 9), (8, 13), (11, 16), (17, 18)}
        chosen = [r for r in rows if tuple(sorted(r[:2])) in sample]
        actual = contributions(*compress(chosen, p), (p-1)//6, batch=13)
        reference = literal(chosen, p)
        self.assertTrue(np.all(reference[..., 1].sum(axis=0) > 0))
        np.testing.assert_allclose(actual, reference, atol=1e-10)

    def test_relations(self):
        reps = [(1, 7), (1, 8), (1, 16), (9, 10), (11, 12), (1, 13), (1, 17), (7, 8)]
        v = valuations(reps)
        idx = np.array(list(product(range(len(v)), repeat=4))).T
        rational = dependent(v @ v.T, idx)
        for tag, subset in zip(rational, idx.T):
            self.assertEqual(tag, rank(v[subset]) < 4)
        # 8^4 = 16^3 requires exponents beyond one.
        self.assertTrue(dependent(v @ v.T, np.array([[1], [2], [4], [6]]))[0])
        x = np.arange(12, dtype=int)
        for m in (3, 6, 12):
            idx = np.array([[1, 2, 3, 4], [2, 4, 6, 8], [5, 8, 2, 1]]).T
            self.assertTrue(short_relation(x, idx, m).all())

    def test_archive(self):
        out = io.StringIO()
        output(csv.writer(out, lineterminator="\n"))
        result = list(csv.DictReader(io.StringIO(out.getvalue())))
        with Path(__file__).with_name("fourfold_relations.csv").open(newline="") as src:
            reference = list(csv.DictReader(src))
        self.assertEqual(len(result), 24)
        self.assertEqual(len(result), len(reference))
        for a, b in zip(result, reference):
            self.assertEqual(a.keys(), b.keys())
            for key in a:
                if key in ("D4", "three_D2sq", "defect", "abs_D4", "abs_defect"):
                    self.assertAlmostEqual(float(a[key]), float(b[key]), delta=2.e-6)
                else:
                    self.assertEqual(a[key], b[key])
        with Path(__file__).with_name("numerator_sums.csv").open(newline="") as src:
            prev = {r["occupancy"]: r for r in csv.DictReader(src) if r["rule"] == "endpoints"}
        for k, label in (("4", "1"), ("0", "2"), ("all", "both")):
            subset = [r for r in result if r["one_member_positions"] == k]
            d4, pair, defect = (sum(float(r[col]) for r in subset)
                                for col in ("D4", "three_D2sq", "defect"))
            self.assertAlmostEqual(d4, float(prev[label]["D4"]), delta=1e-7)
            self.assertAlmostEqual(pair, 3*float(prev[label]["D2"])**2, delta=1e-7)
            self.assertAlmostEqual(defect, pair-d4, delta=1e-7)

    def test_fixed_orbits(self):
        from fourfold_roots import roots
        band, data = read()
        scores = fractions(6, 1297, band, 1.e9*data["distinct"])
        rows = list(roots())
        with Path(__file__).with_name("fourfold_roots.csv").open(newline="") as src:
            expected = list(csv.DictReader(src))
        self.assertEqual(len(expected), len(rows))
        self.assertEqual(len(rows), 30)
        for (j, hole, raw, filtered, mixed), record in zip(rows, expected):
            self.assertEqual(int(record["orbit"]), j)
            self.assertAlmostEqual(hole, -sum(r[-1] for r in scores if r[3] == j))
            np.testing.assert_allclose([hole, raw, filtered, mixed],
                                       [float(v) for v in list(record.values())[3:]], atol=1e-10)
        with Path(__file__).with_name("fourfold_relations.csv").open(newline="") as src:
            prev = [r for r in csv.DictReader(src) if r["one_member_positions"] == "3"]
        self.assertAlmostEqual(sum(-4*h*t for _, h, t, _, _ in rows),
                               sum(float(r["defect"]) for r in prev))
        self.assertAlmostEqual(sum(r[-1] for r in rows),
                               sum(float(r["defect"]) for r in prev if r["short_modular_relation"] == "0"))
        self.assertEqual(sum(r[3] < 0 for r in rows), 28)

    def test_root_moments(self):
        rng = np.random.default_rng(1080)
        K = 9
        m = rng.uniform(-4., 4., (15, K, K))
        g = (m @ m.transpose(0, 2, 1))/K
        d = np.diagonal(g @ g, axis1=1, axis2=2)
        c = np.diagonal(g @ g @ g, axis1=1, axis2=2)
        u = g @ m
        np.testing.assert_allclose((u*u).mean(axis=2), c)
        self.assertTrue(((u**4).mean(axis=2) <= 16*K*d*c).all())
        w = rng.uniform(size=d.shape)
        self.assertLessEqual((w*d*c).sum()**4, (w*d**4).sum()*(w*c*c).sum()*(w*c).sum()**2)
        self.assertEqual(Q(3, 16)+Q(1, 5), Q(31, 80))
        self.assertEqual(Q(8, 5)-Q(129, 80)+Q(5, 500), -Q(1, 400))

    def test_fibres(self):
        rng = np.random.default_rng(1297)
        m = 36
        g = np.arange(m)
        w = abs(rng.normal(size=m))
        for h, k in ((1, 1), (-2, 9), (12, -6), (0, 3)):
            # Use two nonzero exponents, wherever their positions occur.
            e = [h, k, -1, 2]
            j, l = [i for i in range(4) if e[i]][:2]
            x = np.add.outer(e[j]*g, e[l]*g) % m
            for b in range(m):
                self.assertLessEqual(w @ (x == b) @ w, max(abs(e[j]), abs(e[l]))*(w @ w)+1e-10)


if __name__ == "__main__":
    unittest.main()
