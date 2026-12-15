"""Cross-check reflected cells against direct divisibility and admissible subsets."""

import csv
import sys
import unittest
from collections import defaultdict
from fractions import Fraction
from itertools import combinations
from math import gcd, isqrt, prod
from pathlib import Path

from reflected_twins import capacity, experiment, fifth, positions, primes_to, survivors


def direct_capacity(primes, d, length):
    """Test local admissibility of every subset, largest first."""
    for size in range(length, -1, -1):
        for subset in combinations(range(length), size):
            offsets = [6*d*j + h for j in subset for h in (0, 2)]
            if all(len({n % r for n in offsets}) < r for r in primes):
                return size


def table(name):
    with Path(__file__).with_name(name).open(newline="") as stream:
        return [{k: int(v) if k != "region" else v for k, v in row.items()}
                for row in csv.DictReader(stream)]


class ReflectedTwins(unittest.TestCase):
    def test_phases(self):
        for u in (3, 5, 7):
            primes = primes_to(u)
            wheel = prod(primes)
            for d in range(1, 36):
                for length in (0, 1, 2, 3, 4, 5, 8, 17, 35, 38):
                    best = max(sum(gcd((a+6*d*j)*(a+6*d*j+2), wheel) == 1
                                   for j in range(length)) for a in range(wheel))
                    self.assertEqual(capacity(primes, d, length), best)

    def test_admissible_subsets(self):
        for u in (11, 13, 39, 63):
            primes = primes_to(u)
            for d in (1, 2, 29*31, 71*911, 313*8861):
                for length in (3, 6, 9, 12):
                    self.assertEqual(capacity(primes, d, length),
                                     direct_capacity(primes, d, length))

    def test_both_orientations(self):
        for x in (3**5, 5**5-1, 5**5, 5**5+1, 10**4, 7**5, 10**5, 10**6):
            u = fifth(x)
            wheel = prod(primes_to(u))
            ps = [p for p in primes_to(isqrt(x)) if p > u]
            cells = defaultdict(set)
            distribution = [0]*7
            for n in range(x+1):
                if gcd(n*(n+2), wheel) != 1:
                    continue
                left = [p for p in ps if n % p == 0]
                right = [p for p in ps if (n+2) % p == 0]
                for p in left:
                    for q in right:
                        cells[min(p, q), max(p, q)].add(n)
                        hits = len(left)+len(right)
                        if p*q*(u+1) > x+2:
                            self.assertLessEqual(hits, 7)
                        if n+2 < min(p, q)*((u+1)**3 + 1):
                            self.assertLessEqual(hits, 6)
                        if (p*q)**10 > x**9:
                            self.assertGreater(min(p, q)*((u+1)**3 + 1), x+2)
                            self.assertLessEqual(hits, 6)
                            distribution[hits] += 2
            recorded = {r["x"]: r for r in table("reflected_hits.csv")}
            if x in recorded:
                self.assertEqual(distribution[2:], [recorded[x][f"t{t}"] for t in range(2, 7)])
            for p, q in combinations(ps, 2):
                first, length = positions(x, p, q)
                self.assertEqual((first-x-2) % p, 0)
                self.assertEqual((first-x) % q, 0)
                self.assertEqual((first-x-1) % 6, 0)
                values = list(survivors(x, p, q, first, length, wheel))
                self.assertEqual(len(values), len(cells[p, q]))
                self.assertEqual(set(values), cells[p, q])

    def test_example(self):
        x, p, q = 10**8, 313, 8861
        first, length = positions(x, p, q)
        self.assertEqual((first, length), (4186007, 12))
        initial = primes_to(fifth(x))
        self.assertEqual(capacity(initial, p*q, length), 6)
        self.assertEqual(list(survivors(x, p, q, first, length, prod(initial))),
                         [62532077, 45891119, 29250161, 20672711, 37313669, 53954627])

    def test_large_windows(self):
        # Exhaust the CRT product of masks without using the early-exit test
        # on lengths where primes 13, 17 and 19 can still matter.
        for d in (1, 2, 71*911, 1009*15991):
            length = 22
            possible = {(1 << length)-1}
            for r in primes_to(63):
                if r > 2*max(m.bit_count() for m in possible):
                    break
                local = {sum(1 << j for j in range(length)
                             if (a+6*d*j)*(a+6*d*j+2) % r) for a in range(r)}
                possible = {h & m for h in possible for m in local}
            self.assertEqual(capacity(primes_to(63), d, length),
                             max(m.bit_count() for m in possible))

    def test_thresholds(self):
        counts = {r["x"]: r for r in table("reflected_hits.csv")}
        for x, count, mass, added, original, mixed in comparisons():
            threshold = Fraction(17, 1250)+added
            two_terms = threshold + Fraction(mass-counts[x]["t6"], 12*count)
            self.assertLess(original[1], two_terms)
            self.assertGreater(mixed[0], two_terms)
            self.assertGreater(mixed[0], threshold)
            if x <= 10**7:
                self.assertLess(original[1], threshold)
            else:
                self.assertGreater(original[0], threshold)
            if x == 10**7:
                self.assertGreater(original[0], Fraction(17, 1250))

    def test_tables(self):
        rows = table("reflected_twins.csv")
        previous = {row["x"]: row for row in table("signed_tail.csv")}
        self.assertEqual(len(rows), 12)
        counts = {r["x"]: r for r in table("reflected_hits.csv")}
        self.assertEqual(len(counts), 6)
        for power, full, short in zip(range(4, 10), rows[::2], rows[1::2]):
            x = 10**power
            self.assertEqual((full["x"], short["x"]), (x, x))
            self.assertEqual((full["region"], short["region"]), ("all", "short"))
            for r in (full, short):
                self.assertEqual(r["u"], fifth(x))
                self.assertTrue(r["prefix"] <= r["actual"] <= r["rho_two"]
                                <= r["slots"] <= min(r["span"], r["separate"]))
                self.assertEqual(r["slots"]-r["rho_two"], r["slots_ge3"]-r["rho_ge3"])
            ordered = 2*(full["actual"]-short["actual"])
            self.assertEqual(ordered, 2*(full["prefix"]-short["prefix"]))
            hits = counts[x]
            self.assertEqual(ordered, sum(hits[f"t{t}"] for t in range(2, 7)))
            cubic = sum((7-t)*hits[f"t{t}"] for t in range(2, 7))
            self.assertEqual(hits["twelve_times_credit"], cubic)
            self.assertGreaterEqual(previous[x]["tail90_2520"], 210*cubic)
            self.assertGreaterEqual(cubic, ordered)
            if power <= 6:
                for r, expected in zip((full, short), experiment(x)):
                    self.assertEqual(vars(expected), {k: r[k] for k in vars(expected)})


def comparisons():
    from test_signed_tail import profile, read_data, rows
    signed = {r["x"]: (r, old) for r, old in zip(read_data(), rows)}
    data = table("reflected_twins.csv")
    for full, short in zip(data[::2], data[1::2]):
        x = full["x"]
        r, old = signed[x]
        mass = 2*(full["actual"] - short["actual"])
        added = Fraction(mass, 12*r["R"])
        original, mixed = profile(r, old)[-2:]
        yield x, r["R"], mass, added, original, mixed


def report():
    from test_signed_tail import percent
    counts = {r["x"]: r for r in table("reflected_hits.csv")}
    print("x R M added(%) threshold(%) original(%) mixed(%) two_terms(%)")
    for x, count, mass, added, original, mixed in comparisons():
        print(x, count, mass, percent(added), percent(Fraction(17, 1250)+added),
              percent(original), percent(mixed),
              percent(Fraction(17, 1250)+added+Fraction(mass-counts[x]["t6"], 12*count)))


if __name__ == "__main__":
    if "--table" in sys.argv:
        sys.argv.remove("--table")
        report()
    unittest.main()
