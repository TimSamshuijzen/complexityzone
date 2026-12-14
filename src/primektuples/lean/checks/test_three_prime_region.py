"""Finite support, sieve and harmonic checks for THREE_PRIME_REGION.md."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import log, prod
import unittest

from test_quarter_factors import divisors, mobius_power, powers
from three_prime_region import bounds, five_primes, fixed_triple, marked_box, polygon, supported


def original(m, w, t):
    d0 = sum(mobius_power(d, 1) for d in divisors(m) if d*w < m)
    twice_e0 = sum(mobius_power(s, 2) for s in divisors(m) if s <= t
                   for x in divisors(m//s) if x <= w and m//s//x <= w)
    assert twice_e0 % 2 == 0
    return int(sum(powers(m).values()) == 1)-d0+twice_e0//2


def rosser(ps, level, upper):
    # For every odd (upper) or even (lower) prefix, replace its last
    # prime by its cube and test against the level.
    total = 0
    for size in range(len(ps)+1):
        for factors in combinations(sorted(ps, reverse=True), size):
            if all(prod(factors[:i])*factors[i]**3 < level
                   for i in range(0 if upper else 1, size, 2)):
                assert prod(factors) < level
                total += (-1)**size
    return total


class RegionTests(unittest.TestCase):
    def test_selected(self):
        # Toy distinct ranges with the same strict order, including r=w.
        w, t, u = 89, 3, 3
        hits = set()
        for p, q in product((5, 7), (11, 13)):
            for r in range(14, w+1):
                m = p*q*r
                ps = sorted(powers(m))
                if not t*t*w < m < w*w or max(powers(m).values()) > 1:
                    continue
                count = sum(sum(mobius_power(b, 1) for b in divisors(m//(i*j)) if b <= u)
                            for i in ps if i in (5, 7) for j in ps if j in (11, 13)
                            if 13 < m//(i*j) <= w)
                self.assertGreater(m//(ps[-1]*ps[-2]), t)
                before = original(m, w, t)
                if len(ps) == 3:
                    self.assertEqual((before, count), (2, 1))
                    self.assertEqual(before-2*count, 0)
                    hits.add("edge" if r == w else "interior")
                elif before-2*count != before:
                    hits.add("changed")
        self.assertEqual(hits, {"edge", "interior", "changed"})

    def test_geometry(self):
        p, q = Q(199, 1000), Q(302, 1000)
        self.assertLess(q+3*p, 1)
        self.assertLess(4*q+p, Q(403, 266))
        self.assertLess(7*q/4+p, Q(403, 532))
        self.assertLess(p+q, Q(29, 56))
        for x, y in product((Q(1, 2), Q(599, 1000)), repeat=2):
            self.assertLess(x+y-1, p)
            self.assertLess(2*(x+y-1)+Q(1, 5), min(x, y))
        self.assertLess(2*log(2), 1.388)
        self.assertGreater(log(3), 1.098)
        self.assertLess(1+log(2)-.5-1/24, 1.153)
        self.assertGreater(2*1.098-1.153-2*1.388/2.78, 1/25)

    def test_penalty(self):
        self.assertGreater(8-Q(501, 96), Q(278, 100))
        # Threshold exponent for an individual penalty is 96/1000.
        for big in (0, 40, 96, 97, 150, 300):
            for length in (8, 9, 10, 15):
                scales = [big]+[(501-big)//(length-1)]*(length-1)
                cost = sum(max(0, 1-Q(k, 96)) for k in scales)
                self.assertGreaterEqual(cost, Q(278, 100))

    def test_vector_sieve(self):
        for z, level in ((11, 11**4), (13, 13**3), (17, 18)):
            ps = [p for p in (2, 3, 5, 7, 11, 13) if p < z]
            rows = set()
            for size in range(len(ps)+1):
                for factors in combinations(ps, size):
                    row = (rosser(factors, level, False), int(not factors),
                           rosser(factors, level, True))
                    self.assertLessEqual(row[0], row[1])
                    self.assertLessEqual(row[1], row[2])
                    rows.add(row)
            for (la, a, ua), (lb, b, ub) in product(rows, repeat=2):
                self.assertLessEqual(la*ub+ua*lb-ua*ub, a*b)
                self.assertLessEqual(a*b, ua*ub)

    def test_five_prime_bounds(self):
        for n, q, p, d in product((3029, 3041), (3009, 3021),
                                  (1989, 2001), (0, 951)):
            self.assertLess(q+1, n)
            self.assertLess(2*n+p+2*d+8, 10000)
            self.assertLess(2*n+q+4*p+3*d+15, 20000)
            self.assertLess(n+q+5*p+2*d+15, 20000)
        self.assertGreater(7-Q(501, 94), Q(166, 100))
        self.assertGreater(1.098-1.388/1.66, 1/4)
        l, u, model = five_primes()
        self.assertAlmostEqual(l*4, u, places=16)
        self.assertAlmostEqual(model*1e9, 1.8142931492625, places=11)
        h, t = fixed_triple()
        self.assertTrue(h/.366 < t < h/.363)

    def test_zero_and_log_models(self):
        hits = set()
        for u in (3, 5, 7, 11, 17):
            for r in range(u*u+1, 3001):
                if max(powers(r).values()) > 1:
                    continue
                ps = sorted(powers(r))
                s = prod(p for p in ps if p <= u)
                partial = sum(mobius_power(d, 1) for d in divisors(r) if d <= u)
                if s == 1:
                    self.assertEqual(partial, 1)
                elif s <= u:
                    self.assertEqual(partial, 0)
                else:
                    self.assertGreaterEqual(len(ps), 3)
                    self.assertLessEqual(ps[1], u)
                    self.assertGreater(r//ps[-1], u)
                    hits.add((partial > 0)-(partial < 0))
                terms = [(d, mobius_power(d, 1)*log(r//d)/log(r)) for d in divisors(r)]
                short = sum(v for d, v in terms if d <= u)
                tail = sum(v for d, v in terms if d > u)
                self.assertAlmostEqual(short+tail, int(len(ps) == 1), places=13)
                if len(ps) == 2:
                    expected = log(ps[0])/log(r) if ps[0] <= u else 1.
                    self.assertAlmostEqual(short, expected, places=13)
        self.assertEqual(hits, {-1, 0, 1})

    def test_integrals(self):
        for fun in (polygon, supported, marked_box, fixed_triple):
            for x, y in zip(fun(order=12), fun(order=24)):
                self.assertAlmostEqual(x, y, places=12)
        self.assertAlmostEqual(supported()[1],
                               .60241512330188, places=12)
        self.assertAlmostEqual(polygon()[1]/supported()[1], .061499879329126, places=12)
        a, b = marked_box()
        self.assertAlmostEqual(a, log(.200/.199)*log(.302/.301), places=14)
        self.assertTrue(a/.500 < b < a/.498)
        lo, hi = bounds()
        self.assertAlmostEqual(lo*25, hi, places=15)


if __name__ == "__main__":
    unittest.main()
