"""Cross-check the point counts and the exceptional singularities."""
import csv
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import unittest

from reciprocal_sections import EXAMPLES, complete, corners, profile, section


def rank_mod(p, rows):
    """Elimination over F_p on a fresh matrix."""
    r = 0
    for j in range(len(rows[0])):
        pivot = next((i for i in range(r, len(rows)) if rows[i][j] % p), None)
        if pivot is None:
            continue
        rows[pivot], rows[r] = rows[r], rows[pivot]
        scale = pow(rows[r][j], -1, p)
        for i in range(r+1, len(rows)):
            c = scale*rows[i][j]
            rows[i] = [(x-c*y) % p for x, y in zip(rows[i], rows[r])]
        r += 1
    return r


def singular_by_multipliers(p, lines):
    """Enumerate the two multipliers and all roots, with no affine chart.

    The bordered Hessian has a radial null vector. A second null vector
    signals a degenerate point. Divide by the p-1 choices of scaling.
    """
    roots = [[] for _ in range(p)]
    for i in range(1, p):
        roots[i*i % p].append(i)
    counts = [0, 0]
    a, b = map(list, zip(*lines))
    for u, v in product(range(p), repeat=2):
        for r in product(*(roots[(u*x+v*y) % p] for x, y in lines)):
            if sum(r) % p:
                continue
            w = [pow(t, -1, p) for t in r]
            if any(sum(x*y for x, y in zip(row, w)) % p for row in (a, b)):
                continue
            bordered = [[t**3 if j == i else 0 for j in range(8)] + [a[i], b[i]]
                        for i, t in enumerate(r)]
            rank = rank_mod(p, bordered+[a+[0, 0], b+[0, 0]])
            if rank not in (8, 9):
                raise ArithmeticError("unexpected kernel")
            counts[9-rank] += 1
    if any(n % (p-1) for n in counts):
        raise ArithmeticError("incomplete orbit")
    return tuple(n//(p-1) for n in counts)


class ReciprocalSectionsTest(unittest.TestCase):
    def test_examples(self):
        path = Path(__file__).with_name("reciprocal_sections.csv")
        with path.open(newline="") as f:
            saved = list(csv.reader(f))[1:]
        self.assertEqual(len(saved), len(EXAMPLES))
        for (p, x, y), row in zip(EXAMPLES, saved):
            result = profile(p, x, y)
            self.assertEqual(result[:-1], list(map(int, row[:-1])))
            self.assertAlmostEqual(float(result[-1]), float(row[-1]), places=8)
            self.assertEqual(tuple(result[12:14]),
                             singular_by_multipliers(p, corners(x, y)))

    def test_brute(self):
        p = 5
        lines = corners((0, 2, 1, 3), (2, 3, 0, 4))
        count = points = 0
        for free in product(range(1, p), repeat=7):
            w = (1,)+free
            if any(sum(x*y for x, y in zip(row, w)) % p for row in zip(*lines)):
                continue
            count += 1
            points += sum(pow(t, -1, p) for t in w) % p == 0
        self.assertEqual(section(p, lines[::-1], batch=19)[:2], (count, points))
        self.assertAlmostEqual(complete(p, lines)*p*p, p*points-count)

    def test_axes_and_permutations(self):
        p, x, y = EXAMPLES[3]
        lines = corners(x, y)
        expected = section(p, lines)
        self.assertEqual(expected[2:], (1, 0))
        for other in (corners(y, x), corners(x[::-1], y[::-1]),
                      [(3*a, 5*b) for a, b in lines]):
            self.assertEqual(section(p, other), expected)

    def test_ranges(self):
        # The limiting costs in units of eight times the exponent.
        t, beta, separate = Q(8, 81), Q(11, 20), Q(2, 29)
        self.assertEqual(162*t-16, 0)
        self.assertLess(20*t-2, 0)
        self.assertEqual(40*beta-22, 0)
        self.assertLess(29*beta-16, 0)
        self.assertEqual(174*separate-12, 0)
        self.assertLess(185*separate-13, 0)
        self.assertGreater(t, Q(373, 3921))
        self.assertGreater(beta, Q(1034, 1887))
        self.assertGreater(separate, Q(613, 8913))


if __name__ == "__main__":
    unittest.main()
