"""Finite role expansions in TWO_LARGE_COUNTS.md."""
from fractions import Fraction as Q
from itertools import product
from math import prod
import unittest

import numpy as np

from test_quarter_factors import divisors, mobius_power


def expand(primes, w, a, b):
    # Four roles for E and two independent choices for S.
    total = Q()
    for assignment in product(range(8), repeat=len(primes)):
        parts = [prod(p for p, j in zip(primes, assignment) if j//2 == r)
                 for r in range(4)]
        u, v, x, y = parts
        d = prod(p for p, j in zip(primes, assignment) if j % 2)
        sign = (-1)**sum((j < 4)+(j % 2) for j in assignment)
        if max(x, y) <= w:
            total += sign*a(u*v)*b(d)/2
    return total


class BothTests(unittest.TestCase):
    def test_eight_roles(self):
        def a(x):
            return max(Q(), 1-Q(x-1, 16))

        def b(x):
            return max(Q(), 1-Q(x-1, 12))**2

        for ps in ((2, 3), (3, 5, 11), (2, 3, 5, 7)):
            m = prod(ps)
            for w in (6, 11, 17, 35, 101):
                e = sum(mobius_power(d, 2)*a(d) for d in divisors(m)
                        for x in divisors(m//d) if max(x, m//d//x) <= w)/2
                s = sum(mobius_power(d, 1)*b(d) for d in divisors(m))
                self.assertEqual(expand(ps, w, a, b), e*s)

    def test_fourier_and_count(self):
        # Record two rounded log coordinates and the exact prime count.
        sizes = (1, 3, 4)
        roles = ((1, 0, -1), (0, 1, -1), (1, 1, 1), (0, 0, 1))
        shape = (11, 11, 5)
        grid = np.indices(shape)
        g = ((grid[0] <= 3) & (grid[1] >= 4) & (grid[2] == 3)).astype(float)
        direct = 0
        for rr in product(roles, repeat=len(sizes)):
            x, y = (sum(r[j]*s for s, r in zip(sizes, rr)) for j in (0, 1))
            direct += g[x, y, len(sizes)]*prod(r[2] for r in rr)
        total = np.fft.fftn(g)/prod(shape)
        u, v, w = [z/n for z, n in zip(grid, shape)]
        for s in sizes:
            local = sum(a*np.exp(2j*np.pi*(s*(i*u+j*v)+w)) for i, j, a in roles)
            self.assertLessEqual(np.abs(local).max(), len(roles)+1e-12)
            total *= local
        self.assertNotEqual(direct, 0)
        self.assertAlmostEqual(abs(total.sum()-direct), 0)

    def test_thresholds(self):
        self.assertLess(np.log(32)/100, .04)
        self.assertLess(.04, 1/16)
        self.assertLess(2*.04, 1/12)
        self.assertLess(2*.04-2, -7/4)
        self.assertLess(.04-15/8, -7/4)


if __name__ == "__main__":
    unittest.main()
