"""Finite checks for the sharp sieve and prime slots in ROUGH_BLOCKS.md."""

from fractions import Fraction
from itertools import combinations, product
from math import log, prod
import unittest

from test_quarter_factors import divisors, mobius_power, powers
from test_three_prime_region import original


def subsets(items):
    for k in range(len(items)+1):
        yield from combinations(items, k)


def block(hits, cap):
    return sum((-1)**len(s) for s in subsets(hits) if prod(s) <= cap)


def sieve(hits, bands, caps):
    return prod(block(b & hits, c) for b, c in zip(bands, caps))


def projection(small, large, i, j):
    # Coefficient in z^small u^large by exact interpolation at 0,...,4.
    def coeff(n, k):
        a = [Fraction(t**n) for t in range(5)]
        result = Fraction()
        basis = [Fraction(1)]
        for degree in range(5):
            if k <= degree:
                result += a[0]*basis[k]
            a = [y-x for x, y in zip(a, a[1:])]
            basis = [(x-degree*y)/(degree+1)
                     for x, y in zip([Fraction()]+basis, basis+[Fraction()])]
        return result

    return coeff(small, i)*coeff(large, j)


class RoughBlocksTests(unittest.TestCase):
    def test_last_band(self):
        bands = ({31, 37, 41}, {11, 13, 17}, {3, 5, 7})
        primes = sorted(set.union(*bands))
        witnessed = set()
        for caps in ((37, 15, 5), (37*41, 11*17, 15), (1, 1, 1)):
            for subset in subsets(primes):
                hits = set(subset)
                u = sieve(hits, bands, caps)
                self.assertLessEqual(abs(u), 2**len(hits))
                # One mask on both members. Compare with the global expansion.
                direct = sum((-1)**len(t) for t in subsets(subset)
                             if all(prod(b.intersection(t)) <= c
                                    for b, c in zip(bands, caps)))
                self.assertEqual(u, direct)
                if u != int(not hits):
                    j = max(i for i, b in enumerate(bands) if hits & b)
                    witnessed.add(j)
                    bad = hits & bands[j]
                    self.assertGreater(prod(bad), caps[j])
                    self.assertTrue(any(caps[j] < prod(t) <= caps[j]*max(bands[j])
                                        for t in subsets(bad)))
                    self.assertGreater(min(hits), max([1]+[
                        p for b in bands[j+1:] for p in b]))
        self.assertEqual(witnessed, {0, 1, 2})

    def test_budget(self):
        for h in (16, 20, 200):
            for b in (Fraction(33, 1000), Fraction(4, 1000)):
                ratios = [1]+[h*4**j for j in range(16)]
                caps = [b*(1-Fraction(8, h))]+[4*b/(h*2**j) for j in range(16)]
                self.assertLess(sum(caps), b)
                for j in range(1, len(caps)):
                    self.assertEqual(caps[j]*ratios[j], 4*b*2**(j-1))

    def test_prime_slot_projection(self):
        for i, j in ((3, 0), (1, 1)):
            for a in range(5):
                for b in range(5-a):
                    self.assertEqual(projection(a, b, i, j), (a, b) == (i, j))
        for y in (.625001, .6875, .74, .75, .77):
            # Integral of the cumulative large-prime slot.
            integral = log(.375)-log(min(y, .75)-.375)
            self.assertAlmostEqual(integral, max(0, log(.375/(y-.375))))

    def test_marked_free_factor(self):
        # Recover w=r*x*y from the congruence and the moving q interval.
        examples = 0
        for w in range(501, 1450):
            if min(powers(w)) <= 2 or max(powers(w).values()) > 1:
                continue
            bound = 57
            for h in (-2, 2):
                v = w+h
                for d in divisors(w):
                    if d > 45:
                        continue
                    direct = sum(mobius_power(r, 2) for r in divisors(w) if r <= 15
                                 for x in divisors(w//r) if max(x, w//r//x) <= bound)
                    rebuilt = 0
                    for r in divisors(w):
                        if r > 15:
                            continue
                        for slots in product(range(3), repeat=len(powers(d))):
                            dr, dx, dy = [prod(p for p, k in zip(powers(d), slots) if k == i)
                                          for i in range(3)]
                            if r % dr:
                                continue
                            outer = r*dx*dy
                            for q in range(1, bound//dx+1):
                                if w <= r*dx*q*bound and (v-h) % (outer*q) == 0:
                                    rebuilt += mobius_power(r, 2)
                    self.assertEqual(rebuilt, direct)
                    examples += bool(direct and d > 1)
        self.assertGreater(examples, 10)

    def test_pair_mask_on_actual_starts(self):
        bands, caps = ({11, 13, 17, 19}, {5, 7}, {3}), (90, 8, 3)
        seen = set()
        for h in (2, 6):
            w, t = 150, 3
            total, retained, error = 0, 0, 0
            for n in range(10001, 20001, 2):
                fac = powers(n)+powers(n+h)
                if max(fac.values()) > 1:
                    continue
                weight = original(n, w, t)*original(n+h, w, t)
                if not weight:
                    continue
                for m in (n, n+h):
                    p, q = sorted(powers(m), reverse=True)[:2]
                    self.assertLessEqual(p, w)
                    self.assertGreater(m//(p*q), t)
                hits = set(fac) & set.union(*bands)
                u = sieve(hits, bands, caps)
                total += u*weight
                retained += (not hits)*weight
                if u != int(not hits):
                    seen.add(h)
                    error += 2**len(hits)*abs(weight)
            self.assertLessEqual(abs(total-retained), error)
        self.assertEqual(seen, {2, 6})


if __name__ == "__main__":
    unittest.main()
