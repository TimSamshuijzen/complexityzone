"""Direct checks of both reductions in QUARTER_FACTORS.md."""
from collections import Counter
from functools import lru_cache
from itertools import product
from math import comb, prod
import unittest

from central_divisors import power_floor
from quarter_factors import A, B, LOWER, UPPER, biases, four, integrate
from test_mixed import factors


@lru_cache(maxsize=None)
def powers(n):
    return Counter(factors(n))


@lru_cache(maxsize=None)
def divisors(n):
    ds = [1]
    for p, k in powers(n).items():
        ds = [a*p**j for a in ds for j in range(k+1)]
    return ds


def mobius_power(n, j):
    return prod((-1)**k*comb(j, k) for k in powers(n).values())


def limits(x):
    return [power_floor(x, a, 1000) for a in (571, 580, 98, 161, 259, 62, 129)]


def six(d, cuts):
    _, _, t, a, b, v, w = cuts

    @lru_cache(maxsize=None)
    def free(m, i, j):
        if i:
            return sum(free(m//f, i-1, j) for f in divisors(m) if t < f <= a)
        if j:
            return sum(free(m//f, i, j-1) for f in divisors(m) if b < f)
        return int(m == 1)

    ans = [0]*6
    terms = [(-1, 2, w, a, 0, 1), (1, 3, 0, v, 0, 2), (2, 3, t, a, 1, 1),
             (3, 4, 0, v, 2, 1), (-1, 4, t, a, 3, 0), (-3, 5, 0, v, 4, 0)]
    for i, (sign, k, low, high, q, big) in enumerate(terms):
        for f in divisors(d):
            if low < f <= high:
                ans[i] += sign*mobius_power(f, k)*free(d//f, q, big)
    return ans


def shapes(d, cuts):
    """No global divisor test. Return three coefficients by the prime rules."""
    _, _, t, a, b, v, _ = cuts
    large = sorted(p for p in powers(d) if p > b)
    if len(large) == 1 and t < d//large[0] <= a:
        r = d//large[0]
        return [-sum(mobius_power(h, 2) for h in divisors(r) if h > t), 0, 0]
    if len(large) == 2 and d//prod(large) <= v:
        return [0, 2*mobius_power(d//prod(large), 1), 0]
    qs = sorted(p for p in powers(d) if t < p <= a)
    if len(qs) == 4:
        s = d//prod(qs)
        if s <= v and qs[0]*qs[1] > b and qs[3]*s <= a:
            return [0, 0, 2*mobius_power(s, 1)]
    return [0, 0, 0]


def has_middle(d, t, a, b):
    small = prod(p for p in powers(d) if p <= t)
    quarters = sorted(p for p in powers(d) if t < p <= a)
    return (small > a or any(a < p <= b for p in powers(d)) or
            (len(quarters) >= 2 and quarters[0]*quarters[1] <= b) or
            (len(quarters) > 0 and small*quarters[-1] > a))


class QuarterTests(unittest.TestCase):
    def test_six(self):
        seen = [0]*6
        squares = 0
        for exponent in (16, 20, 24, 27):
            cuts = limits(2**exponent)
            l, u, t, a, b, v, w = cuts
            for d in range(l+1, u+1):
                if any(a < f <= b for f in divisors(d)):
                    continue
                squares += int(any(k > 1 for k in powers(d).values()))
                terms = six(d, cuts)
                for i, value in enumerate(terms):
                    seen[i] += int(value != 0)
                change = sum(mobius_power(h, 2) for h in divisors(d) if h <= w)
                self.assertEqual(sum(terms)-change, mobius_power(d, 1), (d, cuts, terms))
        self.assertGreater(min(seen), 0)
        self.assertGreater(squares, 0)

    def test_shapes(self):
        seen = [0]*3
        for exponent in (16, 20, 24, 27):
            cuts = limits(2**exponent)
            l, u, t, a, b, v, w = cuts
            for d in range(l+1, u+1):
                if any(k > 1 for k in powers(d).values()):
                    continue
                good = any(a < f <= b for f in divisors(d))
                self.assertEqual(good, has_middle(d, t, a, b), (d, cuts))
                direct = mobius_power(d, 1)+sum(mobius_power(f, 2) for f in divisors(d) if f <= t)
                parts = shapes(d, cuts)
                for i, value in enumerate(parts):
                    seen[i] += int(value != 0)
                self.assertEqual(sum(parts), 0 if good else direct, (d, cuts, parts))
        self.assertGreater(min(seen), 0)

    def test_prime_forced(self):
        found = 0
        for exponent in (16, 20, 24, 27):
            l, u, t, a, b, v, w = limits(2**exponent)
            for d in range(l+1, u+1):
                if any(k > 1 for k in powers(d).values()):
                    continue
                for f in divisors(d):
                    if v < f <= t:
                        direct = sum(1 for p in powers(d) if p > b and d//p <= a and d//p % f == 0)
                        expected = int(not any(a < g <= b for g in divisors(d)))
                        self.assertEqual(direct, expected, (d, f))
                        found += direct
        self.assertGreater(found, 0)

    def test_multiple_marks(self):
        # Exponents in ten thousandths. Each element of xs is the log
        # of one prime, separate from the (possibly composite) marks.
        u, a, b, m = 5880, 1761, 2359, 1170
        t = b-a
        self.assertLess(2*u-10000, a)
        self.assertLess(b, 20000-3*u)
        self.assertLess(max(u-2*b, a-t), m)
        self.assertLess(m, min(10000-3*u/2, 2*t, a))
        counts = [0]*5
        for marks in ((585, 585), (315, 415, 440), (585, 195, 195, 195)):
            self.assertEqual(sum(marks), m)
            self.assertLess(max(marks), t)
            for x, y, z in product((1, 300, 590, 591, 592, 598, 1176, 1761, 1762, 2359), repeat=3):
                xs = sorted([x, y, z, u-m-x-y-z])
                if xs[0] <= 0:
                    continue
                small = [q for q in xs if q <= b]
                forced = [q for q in xs if u-q <= a]
                if small and small[-1] > a-m:
                    chosen = small[-1]
                    used = 0
                    for mark in marks:
                        if chosen > a:
                            break
                        chosen += mark
                        used += 1
                    self.assertLess(a, chosen)
                    self.assertLessEqual(chosen, b)
                    self.assertFalse(forced)
                    counts[min(used, 2)] += 1
                elif sum(small)+m > a:
                    chosen = m
                    for q in small:
                        if chosen > a:
                            break
                        chosen += q
                    self.assertLess(a, chosen)
                    self.assertLessEqual(chosen, b)
                    self.assertFalse(forced)
                    counts[3] += 1
                else:
                    self.assertEqual(forced, [xs[-1]])
                    counts[4] += 1
        self.assertGreater(min(counts), 0)

    def test_bias(self):
        pair, fixed, moving = biases()
        self.assertAlmostEqual(pair, 0.037335983504645, places=12)
        self.assertAlmostEqual(fixed+moving, 0.003524176634649, places=12)

        # Independent coordinates. Use successive gaps of the four logs and
        # differentiate the entire moving slice, including the moving cap.
        def gaps(w, cap):
            r, s = w-2*B, 4*cap-w
            split = (s-r)/2
            self.assertTrue(0 < split < s/3 < r)

            def outer(k):
                side = min(r-k, s-3*k)

                def inner(i):
                    def density(j):
                        x = (w-3*i-2*j-k)/4
                        return 0.5/(x*(x+i)*(x+i+j)*(x+i+j+k))
                    return integrate(density, 0, (side-i)/2, 8)
                return integrate(inner, 0, side, 8)
            return integrate(outer, 0, split, 8)+integrate(outer, split, s/3, 8)

        for w in (LOWER, (LOWER+UPPER)/2, UPPER):
            self.assertAlmostEqual(gaps(w, A), four(w, 10), places=11)

        def score(v):
            return integrate(lambda w: (1-w)*gaps(w-v, A-v), LOWER, UPPER, 8)
        h = 1.e-6
        self.assertAlmostEqual((score(-h)-score(h))/(2*h), fixed+moving, places=10)

    def test_tied_cutoffs(self):
        # Exponents are thousandths of the original log scale.
        def all_sums(xs):
            ss = [0]
            for x in xs:
                ss += [s+x for s in ss]
            return ss
        for a, b, c in product((1, 10, 62, 98, 99, 129, 130, 161, 162, 259, 260), repeat=3):
            xs = [a, b, c, 580-a-b-c]
            if min(xs) <= 0:
                continue
            q = sorted(x for x in xs if 98 < x <= 161)
            small = sum(x for x in xs if x <= 98)
            check = (small > 161 or any(161 < x <= 259 for x in xs) or
                     (len(q) >= 2 and q[0]+q[1] <= 259) or (len(q) > 0 and q[-1]+small > 161))
            self.assertEqual(check, any(161 < s <= 259 for s in all_sums(xs)), xs)


if __name__ == "__main__":
    unittest.main()
