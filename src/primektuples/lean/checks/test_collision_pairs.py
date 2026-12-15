"""Check the transfer bounds by listing ordered pairs of starts at each prime."""
import unittest
from math import exp, gcd, isqrt, log, log1p, prod


class CollisionTests(unittest.TestCase):
    def check_interval(self, offsets, x, u, y, buffer):
        primes = [p for p in range(2, y + 1)
                  if all(p % q for q in range(2, isqrt(p) + 1))]
        product = [prod(n + h for h in offsets) for n in range(x + 1)]
        initial = prod(p for p in primes if p <= u)
        alive = {n for n, value in enumerate(product) if gcd(initial, value) == 1}
        start = len(alive)
        k = len(offsets)
        cost = 7 + 2 * k**2 * log(2 * (x + 1)) / log(u)
        exchange = energy = loss = 0.0
        exceptions = dict.fromkeys((0, 0.25, 0.26, 0.5, 1, 2), 0)
        counts = [0, 0, 0]  # coincident hits, mixed pairs, empty rows
        for p in primes:
            if p <= u:
                continue
            before = len(alive)
            survivors = {m for m in alive if product[m] % p}
            rows = [{n for n in alive if (n + h) % p == 0} for h in offsets]
            self.assertEqual(set.union(*rows), alive - survivors)
            self.assertEqual(sum(map(len, rows)), before - len(survivors))
            loss -= log1p(-k / p)
            for row in rows:
                d = len(row)
                if d == 0:
                    counts[2] += 1
                    continue
                comparisons = []
                for n in row:
                    if n <= buffer:
                        continue
                    partners = replacements = 0
                    for m in alive:
                        if m <= buffer or abs(n - m) <= buffer:
                            continue
                        common = gcd(product[n], product[m])
                        if common == 1:
                            self.assertIn(m, survivors)
                            replacements += 1
                        if m in row:
                            self.assertEqual((n - m) % p, 0)
                            self.assertEqual(common == p,
                                             gcd(product[n] // p, product[m] // p) == 1)
                            partners += common == p
                    self.assertGreaterEqual(replacements, before - cost * buffer)
                    comparisons.append((partners, replacements))
                same = sum(a for a, _ in comparisons)
                mixed = sum(j for _, j in comparisons)
                counts[0] += same
                counts[1] += mixed
                ratio = same / (mixed + buffer * d)
                self.assertLessEqual(mixed, d * len(survivors))
                self.assertLessEqual(p * d**2, p * same + cost * buffer * d)
                self.assertLessEqual(d, ratio * (len(survivors) + buffer) + cost * buffer / p)
                for t in exceptions:
                    if all(p * a > t * (j + buffer) for a, j in comparisons):
                        exceptions[t] += len(comparisons)
                    else:
                        self.assertLessEqual(p * d, t * (len(survivors) + buffer) + cost * buffer)
                exchange += ratio
                energy += p * same / ((before + buffer) * (len(survivors) + buffer))
            alive = survivors

        drop = log((start + buffer) / (len(alive) + buffer))
        self.assertLessEqual(drop**2, loss * (energy + cost))
        self.assertLessEqual((start + buffer) * exp(-exchange),
                             len(alive) + buffer + cost * buffer * loss)
        self.assertLessEqual(exchange, drop + (cost + 1) * (cost + 2))
        for t, charged in exceptions.items():
            self.assertLessEqual((start + buffer) * exp(-t * loss),
                                 len(alive) + buffer + cost * buffer * loss + charged)
        self.assertEqual(list(exceptions.values()), sorted(exceptions.values(), reverse=True))
        return counts, exceptions, exchange

    def test_worked_example(self):
        counts, exceptions, exchange = self.check_interval((0, 2), 121, 5, 11, 122 / 5)
        self.assertEqual(counts, [2, 12, 1])
        self.assertEqual(exceptions[0.25], 2)
        self.assertEqual(exceptions[0.26], 0)
        self.assertAlmostEqual(exchange, 10 / 269)

    def test_intervals(self):
        totals = [0, 0, 0]
        for offsets, x, u, y in [((0, 2), 121, 5, 11),
                                 ((1, 5), 1200, 7, 29),
                                 ((0, 2, 6), 3000, 11, 54),
                                 ((0, 2), 10000, 13, 100)]:
            for scale in (1, 1.75):
                with self.subTest(offsets=offsets, x=x, scale=scale):
                    counts, _, _ = self.check_interval(offsets, x, u, y, scale * (x + 1) / u)
                    totals = [a + b for a, b in zip(totals, counts)]
        self.assertTrue(all(totals))


if __name__ == '__main__':
    unittest.main()
