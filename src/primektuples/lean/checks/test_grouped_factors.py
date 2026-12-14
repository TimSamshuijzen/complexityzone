"""Exact finite tests for GROUPED_FACTORS.md."""
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
import unittest

import numpy as np

from grouped_factors import hits, plans, routes


def parts(items, size):
    for selected in combinations(range(len(items)), size):
        first = tuple(items[i] for i in selected)
        rest = tuple(v for i, v in enumerate(items) if i not in selected)
        yield first, rest


def short(block, cutoff):
    return sum((-1)**i for i in range(len(block)+1)
               for d in combinations(block, i) if sum(d) <= cutoff)


def rank(state):
    return 2000-sum(v for row in state for v in row if v >= 375)


def base(state):
    # A test weight with no cancellation built in.
    return (3+sum(x*x for x in state[0]))*(1-len(state[1]))


@lru_cache(maxsize=None)
def choices(core, other, lower):
    return sum(1 for _ in plans(core, other, lower))


@lru_cache(maxsize=None)
def entries(state):
    rows = []
    for side in range(2):
        member, other = state[side], state[1-side]
        for size in range(1, len(member)-1):
            for block, core in parts(member, size):
                r = sum(block)
                if r > 500 or r <= 375 or sum(core)-max(core) <= 99:
                    continue
                count = choices(core, other, side == 0)
                if count:
                    merged = tuple(sorted((*core, r)))
                    child = (other, merged) if side else (merged, other)
                    rows.append((count, side, block, child))
    return rows


def singles(state):
    return sum(cnt for cnt, _, block, _ in entries(state) if len(block) == 1)


def correction(state, inner, cutoff, include_single):
    total = Fraction()
    for cnt, _, block, child in entries(state):
        if not include_single and len(block) == 1:
            continue
        mu = short(block, cutoff)
        if mu:
            assert singles(child) >= cnt
            if len(block) > 1:
                assert rank(child)+cutoff < rank(state)
            total += Fraction(mu*cnt, singles(child))*inner(child, cutoff)
    return total


@lru_cache(maxsize=None)
def residual(state, cutoff):
    return base(state)-correction(state, residual, cutoff, False)


class GroupedTests(unittest.TestCase):
    def test_composite_witness(self):
        # Both constituent pairs can be chosen in several labeled ways.
        candidates = list(plans((105, 105, 185, 185), (120, 180, 230, 230, 240)))
        self.assertEqual(len(candidates), 4)
        self.assertEqual(set(candidates), {(290, 185, 105, 300, 2, 2)})
        self.assertEqual(routes(360, 250, 0, 369), (True, False))
        self.assertEqual(routes(330, 330, 0, 333), (False, False))

    def test_small_prefix(self):
        # Greedy cuts of a list of small logarithmic lengths. The grid
        # and maximal length are both 10, with ties at a prefix sum.
        for lens in ((1, 3, 5, 6, 8, 10), (2, 2, 2, 8, 9), (10, 10, 10), ()):
            prefix = [sum(lens[:i]) for i in range(len(lens)+1)]
            for assignment in product(range(3), repeat=len(lens)):
                x, y, z = [sum(t for t, j in zip(lens, assignment) if j == i)
                           for i in range(3)]
                a, b = [max(p for p in prefix if p <= target//10*10)
                        for target in (x, x+y)]
                self.assertLessEqual(max(abs(x-a), abs(y-(b-a)), abs(z-(sum(lens)-b))), 20)

    def test_merge_and_cancel(self):
        triples = [(250, 360, 390), (280, 351, 369), (200, 320, 480),
                   (160, 360, 480), (300, 330, 370), (220, 340, 440)]
        examples = triples+[(105, 105, 185, 185, 420), (120, 180, 230, 230, 240),
                            (80, 200, 320, 400), (40, 100, 220, 300, 340),
                            (30, 60, 170, 180, 200, 360), (40, 60, 110, 150, 280, 360)]
        cases = set()
        for state in product(examples, repeat=2):
            rows = entries(state)
            if {side for _, side, block, _ in rows if len(block) == 1} == {0, 1}:
                cases.add("both")
            if any(len(block) > 1 and entries(child) and any(
                    len(v) > 1 and other != side for _, other, v, _ in entries(child))
                   for _, side, block, child in rows):
                cases.add("alternating")
            for cutoff in (1, 50, 80):
                actual = base(state)-correction(state, residual, cutoff, True)
                if singles(state):
                    self.assertEqual(actual, 0)
                    if base(state) != residual(state, cutoff):
                        cases.add("overlap")
                else:
                    self.assertEqual(actual, residual(state, cutoff))
                    if actual != base(state):
                        cases.add("compensation")
                for _, _, block, _ in rows:
                    if not short(block, cutoff):
                        cases.add("zero")
                    if short(block, cutoff) < 0:
                        cases.add("negative")
        self.assertEqual(cases, {"both", "alternating", "overlap", "compensation", "zero", "negative"})

    def test_pair_geometry(self):
        rows = [(250, 360, 390), (200, 320, 480), (280, 351, 369),
                (224, 351, 425), (300, 330, 370), (120, 410, 470)]
        for row, opposite in product(rows, repeat=2):
            old, p, either = hits(*(tuple(np.array([x/1000]) for x in r)
                                    for r in (row, opposite)))
            for lower, check in ((True, either), (False, p)):
                result = any(list(plans(core, opposite, lower))
                             for _, core in parts(row, 1))
                self.assertEqual(bool(check[0]), result)
            self.assertTrue(not old[0] or either[0])


if __name__ == "__main__":
    unittest.main()
