"""Exact checks for the prime interval calculation in BAND_COUNTS.md."""
from fractions import Fraction as Q
from itertools import product
from math import e, prod
import unittest

from survival import primes_through
from test_mixed import factors


def interval_weight(m, primes):
    return 1-sum(m % p == 0 for p in primes)


class IntervalTests(unittest.TestCase):
    def test_integer_comparison(self):
        for h in ((0, 2), (0, 2, 6), (0, 2, 6, 8)):
            for y in (2, 3, 5):
                band = [p for p in primes_through(int(y**e)) if p > y]
                signed = 0
                expanded = 0
                for n in range(1001, 2001):
                    fs = [factors(n+i) for i in h]
                    if any(min(ps) <= y for ps in fs):
                        continue
                    a = [interval_weight(n+i, band) for i in h]
                    flags = [len(ps) == 1 for ps in fs]
                    self.assertTrue(all(ai == 1 for ai, prime in zip(a, flags) if prime))
                    failures = len(h)-sum(flags)
                    signed += max(0, failures-1)*prod(a)
                    expanded += int(all(flags))+(len(h)-1)*prod(a)-sum(
                        prod(a[:i]+a[i+1:]) for i, prime in enumerate(flags) if prime)
                    self.assertEqual(expanded, signed)

    def test_distinct_prime_assignment(self):
        # Directly enumerate conditional residues for the larger primes.
        # Compare to the expansion over injective assignments, with
        # and without one designated prime position.
        band = (7, 11, 13)
        h = (0, 2, 6)
        for designated in (None, *h):
            active = [i for i in h if i != designated]
            spaces = [[a for a in range(p)
                       if designated is None or (a+designated) % p] for p in band]
            actual = 0
            for residues in product(*spaces):
                actual += prod(1-sum((a+i) % p == 0 for p, a in zip(band, residues))
                               for i in active)
            actual = Q(actual, prod(map(len, spaces)))
            expected = Q(0)
            for roles in product((None, *band), repeat=len(active)):
                selected = [p for p in roles if p is not None]
                if len(selected) == len(set(selected)):
                    expected += prod(Q(-1, p-int(designated is not None)) for p in selected)
            self.assertEqual(expected, actual)


if __name__ == "__main__":
    unittest.main()
