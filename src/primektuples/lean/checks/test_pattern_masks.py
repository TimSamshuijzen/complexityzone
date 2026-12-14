"""Exact finite tests for the law in PATTERN_MASKS.md."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
import unittest


def subsets(vertices):
    for size in range(len(vertices)+1):
        for chosen in combinations(sorted(vertices), size):
            yield frozenset(chosen)


def mask(h, r, t):
    k = len(h)
    return {word: r**len(word)*(1-r)**(k-len(word))
            + (t-1)*r**k*(-1)**(k-len(word)) for word in subsets(h)}


def sample_law(vertices, h, r, t):
    """Convolve the actual independent words, including boundary masks."""
    law = {vertices: Q(1)}
    word_law = mask(h, r, t)
    for start in sorted({v-i for v in vertices for i in h}):
        veto = defaultdict(Q)
        for word, mass in word_law.items():
            zeroes = vertices.intersection(start+i for i in h-word)
            veto[zeroes] += mass
        updated = defaultdict(Q)
        for old, p in law.items():
            for zeroes, q in veto.items():
                updated[old-zeroes] += p*q
        law = updated
    return law


def copies(s, h):
    return sum(all(start+i in s for i in h) for start in s)  # min(h) = 0


class MaskTests(unittest.TestCase):
    def test_exact_marginals(self):
        for k in range(2, 7):
            h = frozenset(range(k))
            for t in (Q(0), Q(1, 3), Q(1), Q(2), Q(7)):
                r = 1/(1+max(Q(1), abs(t-1)))
                law = mask(h, r, t)
                self.assertGreaterEqual(min(law.values()), 0)
                for forced in subsets(h):
                    # Every specified proper subword, with arbitrary zeroes.
                    marginal = defaultdict(Q)
                    for word, p in law.items():
                        marginal[word & forced] += p
                    for ones in subsets(forced):
                        expected = (law[ones] if forced == h else
                                    r**len(ones)*(1-r)**len(forced-ones))
                        self.assertEqual(marginal[ones], expected)
                self.assertEqual(law[h], t*r**k)

    def test_only_active_words(self):
        # A finite collection of eligible sites, with two overlapping
        # active copies. No normalization is charged for inactive words.
        h = frozenset((0, 2, 6))
        sites = frozenset((5, 7, 11, 13, 17, 23))
        active = [u for u in sites if all(u+i in sites for i in h)]
        self.assertEqual(active, [5, 11])
        for r, t in ((Q(1, 2), 0), (Q(1, 3), 3)):
            law = mask(h, r, t)
            for s in subsets(sites):
                result = Q(1)
                for u in active:
                    forced = {v-u for v in s if v-u in h}
                    result *= sum(p for word, p in law.items()
                                  if forced <= word)/r**len(forced)
                self.assertEqual(result, t**copies(s, h))

    def test_partition_coordinates(self):
        for h, p in [((0, 2), 2), ((0, 2, 6), 3), ((0, 2, 6, 8), 2),
                     ((0, 4, 6, 10, 12, 16), 3)]:
            k = len(h)
            d = max(h)+1
            self.assertEqual(k % p, 0)
            self.assertEqual(len({(7-i) % d for i in h}), k)
            words = [w for w in product(range(p), repeat=k) if sum(w) % p == 1]
            self.assertTrue(all(len(set(w)) > 1 for w in words))
            self.assertEqual(len(words), p**(k-1))
            for i in range(k):
                self.assertEqual(len({w[:i]+w[i+1:] for w in words}), len(words))

    def test_overlapping_translates(self):
        vertices = frozenset(range(7))
        for h in (frozenset((0, 2)), frozenset((0, 2, 4)), frozenset((0, 2, 6))):
            for r, t in ((Q(1, 2), 0), (Q(1, 3), Q(1, 2)), (Q(1, 4), 4)):
                law = sample_law(vertices, h, r, t)
                self.assertEqual(sum(law.values()), 1)
                self.assertGreaterEqual(min(law.values()), 0)
                for s in subsets(vertices):
                    actual = sum(p for word, p in law.items() if s <= word)
                    self.assertEqual(actual, r**(len(h)*len(s))*t**copies(s, h))


if __name__ == "__main__":
    unittest.main()
