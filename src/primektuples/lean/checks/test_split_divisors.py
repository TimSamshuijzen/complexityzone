"""Finite verifications for SPLIT_DIVISORS.md."""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb, log, prod
from random import Random
import unittest


def subsets(xs):
    n = len(xs)
    for mask in range(1 << n):
        yield ([x for i, x in enumerate(xs) if mask & (1 << i)],
               [x for i, x in enumerate(xs) if not mask & (1 << i)])


# Exponents in billionths. Small primes need not have identical exponents.
L, U, LOW, HIGH = 571000000, 590000000, 181000000, 229000000
EPS, RHO, WIDTH = 1000000, 200000, 80
J = (U+RHO-1)//RHO


def counts(xs):
    return Counter(x//WIDTH for x in xs if x > RHO)


def choose(xs):
    """Select the cell's first successful vector, using just the bin data."""
    total = sum(xs)//WIDTH*WIDTH
    by_bin = counts(xs)
    bins = sorted(by_bin)
    for parts in product(*(range(by_bin[i]+1) for i in bins)):
        a = dict(zip(bins, parts))
        if sum((i+1)*WIDTH*a[i] for i in bins) > HIGH:
            continue
        if total-sum((i+1)*WIDTH*(by_bin[i]-a[i]) for i in bins) < LOW:
            continue
        size = prod(comb(by_bin[i], a[i]) for i in bins)
        return Counter(a), size
    return None


def separated(a, b, chosen):
    if counts(a) != chosen:
        return False
    sa, sb = [[x for x in ys if x <= RHO] for ys in (a, b)]
    if not LOW <= sum(a) <= HIGH:
        return False
    if not sa:
        return True
    return sum(a)-max(sa) < LOW and max(sa) < min(sb, default=RHO+1)


class SplitTests(unittest.TestCase):
    def test_windows(self):
        self.assertLess(2*U-10**9, LOW)
        self.assertLess(HIGH, 2*10**9-3*U)
        self.assertLess(2*HIGH, L)
        boundary = Fraction(10**9, 8000)
        self.assertLess(2*U-10**9+4*boundary, LOW)
        self.assertEqual(2*(2*U-10**9)+HIGH+8*boundary, U)
        self.assertGreater(4*LOW, U)
        self.assertLess(RHO, EPS/4)
        self.assertLessEqual(WIDTH*(4*J+4), EPS)
        v, low, high = 655, 170, 185
        self.assertLess(v-500, low)
        self.assertLess(high, 1500-2*v)
        self.assertLess(2*high, 490)
        self.assertGreater(3*low, 500)
        self.assertLess(3*high, 599)
        self.assertGreater(4*low, v)
        for j in range(4):
            self.assertEqual(j-comb(j, 2), int(j in (1, 2)))

    def test_three_prime_bias(self):
        a, b, l, u = (Fraction(x, 1000) for x in (181, 229, 571, 590))
        self.assertLess(3*a, l)
        self.assertLess(u-2*a, b)
        self.assertLess(u, 4*a)

        def low(w):
            return (w-3*a)**2/(12*(w/3)**3)

        def high(w):
            return (w-3*a)**2/(12*a*a*(w-2*a))

        lower = (1-u)*low(u)-(1-l)*high(l)+(u-l)*low(l)
        upper = (1-u)*high(u)-(1-l)*low(l)+(u-l)*high(u)
        self.assertGreater(lower, Fraction(600, 100000))
        self.assertLess(upper, Fraction(651, 100000))

        # Numerical check of the displayed decimal, separate from the strict bounds.
        a, l, u = map(float, (a, l, u))

        def integral(f, left, right, steps=96):
            h = (right-left)/steps
            return h/3*sum((1 if j in (0, steps) else 4 if j % 2 else 2)*f(left+j*h)
                           for j in range(steps+1))

        def density(w):
            return integral(lambda x: log((w-x-a)/a)/(3*x*(w-x)), a, w-2*a)

        c = (1-u)*density(u)-(1-l)*density(l)+integral(density, l, u)
        self.assertAlmostEqual(c, 0.006209147328, places=10)
        self.assertLess(lower, c)
        self.assertLess(c, upper)

    def test_factor_selection(self):
        fixtures = [[193000019, 193000023, 193000047],
                    [180800001, 99999, 110001, 120001, 400000000],
                    [182000000, 394000000], [228000000, 349000000],
                    [580000000], [285999999, 288000000]]
        rng = Random(23)
        for _ in range(150):
            total = rng.randrange(L+1, U+1)
            splits = sorted(rng.sample(range(1, total), rng.randint(1, 6)))
            fixtures.append([b-a for a, b in zip([0]+splits, splits+[total])])
        repeated = crossings = rejected = 0
        for xs in fixtures:
            self.assertLess(L, sum(xs))
            self.assertLessEqual(sum(xs), U)
            self.assertEqual(len(set(xs)), len(xs))
            inner = any(LOW+EPS <= sum(a) <= HIGH-EPS for a, _ in subsets(xs))
            answer = choose(xs)
            if answer is None:
                self.assertFalse(inner)
                rejected += 1
                continue
            vector, size = answer
            hits = [a for a, b in subsets(xs) if separated(a, b, vector)]
            self.assertEqual(len(hits), size, xs)
            repeated += size > 1
            crossings += any(min(a) <= RHO for a in hits)
        self.assertGreater(min(repeated, crossings, rejected), 0)


if __name__ == "__main__":
    unittest.main()
