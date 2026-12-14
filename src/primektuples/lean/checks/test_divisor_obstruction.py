"""Permutation and actual-integer checks for DIVISOR_OBSTRUCTION.md."""
from collections import defaultdict
from fractions import Fraction
from itertools import combinations, permutations
from math import factorial
import unittest

from divisor_obstruction import density, discrepancies, perturbation, prime_flags


def cycles(perm):
    seen = set()
    blocks = []
    for i in range(len(perm)):
        if i not in seen:
            indices = []
            j = i
            while j not in seen:
                seen.add(j)
                indices.append(j)
                j = perm[j]
            blocks.append(frozenset(indices))
    return blocks


class ObstructionTests(unittest.TestCase):
    def test_invisible_permutations(self):
        for r in range(3, 7):
            sums = defaultdict(int)
            prime = 0
            for perm in permutations(range(r)):
                groups = cycles(perm)
                sign = (-1)**(len(groups)-1)
                if len(groups) == 1:
                    prime += sign
                for size in range(len(groups)+1):
                    for obs in combinations(groups, size):
                        if sum(map(len, obs)) <= r-2:
                            sums[obs] += sign
            self.assertEqual(prime, factorial(r-1))
            self.assertEqual(set(sums.values()), {0})

    def test_exact_discrepancies(self):
        x, width = 10**6, 100000
        bits = prime_flags(x+width+2)
        responses = []
        for h, nt in ((0, 87), (2, 85)):
            f, size, scale = perturbation(x, x+h, x+width+h, 6, (5+h) % 6, bits)
            self.assertEqual((size, scale), (nt, 1))
            self.assertLessEqual(max(map(abs, f.values())), 1)
            self.assertTrue(all(x < n-h <= x+width and (n-h) % 6 == 5 for n in f))
            self.assertEqual(discrepancies(f, 5623), {})
            self.assertTrue(discrepancies(f, 12000))
            responses.append(sum(w for n, w in f.items() if bits[n]))
        self.assertEqual(responses, [174, 170])
        self.assertEqual(Fraction(responses[0]*responses[1], len(range(x+1+(5-x-1) % 6,
                                                                      x+width+1, 6))),
                         Fraction(29580, 16667))

    def test_constants(self):
        self.assertAlmostEqual(density(8), density(32), places=13)
        self.assertAlmostEqual(density()**2, .00506678693401044, places=14)


if __name__ == "__main__":
    unittest.main()
