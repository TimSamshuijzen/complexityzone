"""Check the per-start recovery and the resulting short-product thresholds.

With --table, print percentages relative to the fifth-root population.
"""

import sys
import unittest
from fractions import Fraction
from itertools import permutations
from math import gcd, isqrt, prod

from reflected_twins import fifth, primes_to
from test_reflected_twins import table
from test_signed_tail import percent, profile, read_data, rows


def rate(t):
    if t == 6:
        return Fraction(7, 6)
    return Fraction(1, t) if t <= 3 else Fraction(1, 4)


def allowances():
    for row, signed, old_row in zip(table("shared_credit.csv"), read_data(), rows):
        x, r = row["x"], row["R"]
        original, mixed = profile(signed, old_row)[-2:]
        mass = sum(row[f"t{t}"] for t in range(2, 7))
        six = row["t6"]
        base = Fraction(17, 1250)
        old = base + Fraction(2*mass-six, 12*r)
        quarter = base + Fraction(mass, 4*r)
        shared = quarter + Fraction(11*six, 12*r)
        full = base + sum(rate(t)*row[f"t{t}"] for t in range(2, 7))/r
        yield x, old, quarter, shared, full, original, mixed


class SharedCredit(unittest.TestCase):
    def check_start(self, x, u, n, left, right, tail):
        t = len(left)+len(right)
        self.assertLessEqual(max(len(left), len(right)), 3)
        self.assertEqual(len(set(left+right)), t)
        ordered = tuple(permutations(left+right, 2))
        fixed = {(p, q) for p, q in ordered if p*q*(u+1) <= x+2}
        self.assertTrue(all((p*q)**10 <= x**9 for p, q in fixed))
        self.assertTrue(fixed.isdisjoint(tail))
        for member, factors in ((n, left), (n+2, right)):
            if len(factors) == 3:
                self.assertEqual(member, prod(factors))
                self.assertLessEqual(sum(p**5 > x**2 for p in factors), 1)
                self.assertTrue(set(permutations(factors, 2)) <= fixed)
        if t == 5:
            self.assertLessEqual(len(tail), 4)
            self.assertGreaterEqual(len(fixed), 6)
        if t == 6:
            self.assertEqual(len(tail), 2)
            self.assertGreaterEqual(len(fixed), 24)
            large = [{p, q} for p in left for q in right if (p, q) not in fixed]
            self.assertTrue(set.intersection(*large))
        # Give every remaining pair the full reciprocal, an upper bound
        # on any chosen line, even in a cell with many other starts.
        fixed_pay = Fraction(7-t, 12)*len(fixed)
        other_pay = Fraction(len(ordered)-len(fixed)-len(tail), t)
        self.assertLessEqual(fixed_pay+other_pay+rate(t)*len(tail), t-1)

    def test_direct(self):
        records = {row["x"]: row for row in table("shared_credit.csv")}
        for x in [3**5, 5**5-1, 5**5, 5**5+1] + [n for n in records if n <= 10**6]:
            u = fifth(x)
            wheel = prod(primes_to(u))
            ps = [p for p in primes_to(isqrt(x)) if p > u]
            counts = [0]*7
            stars = [0]*4
            four = 0
            for n in range(x+1):
                if gcd(n*(n+2), wheel) != 1:
                    continue
                left = [p for p in ps if n % p == 0]
                right = [p for p in ps if (n+2) % p == 0]
                pairs = {(p, q) for p in left for q in right if (p*q)**10 > x**9}
                if pairs:
                    tail = pairs | {(q, p) for p, q in pairs}
                    self.check_start(x, u, n, left, right, tail)
                    t = len(left)+len(right)
                    counts[t] += len(tail)
                    if t == 5 and len(tail) == 4:
                        four += 4
                    if t == 6:
                        k = sum(p*q*(u+1) > x+2 for p in left for q in right)
                        stars[k] += len(tail)
            if x in records:
                self.assertEqual(counts[2:], [records[x][f"t{t}"] for t in range(2, 7)])
                self.assertEqual(stars[1:], [records[x][f"star{k}"] for k in range(1, 4)])
                self.assertEqual(four, records[x]["t5_four"])

    def test_tables(self):
        reflected = {r["x"]: r for r in table("reflected_hits.csv")}
        shared = table("shared_credit.csv")
        self.assertEqual(len(shared), 19)
        for r, old in zip(shared, read_data()):
            x = r["x"]
            self.assertEqual((x, r["R"]), (old["x"], old["R"]))
            self.assertTrue(old["cut90"]**10 <= x**9 < (old["cut90"]+1)**10)
            self.assertEqual(r["star1"]+r["star2"]+r["star3"], r["t6"])
            self.assertLessEqual(r["t5_four"], r["t5"])
            self.assertEqual(r["t5_four"] % 4, 0)
            if x in reflected:
                for t in range(2, 7):
                    self.assertEqual(r[f"t{t}"], reflected[x][f"t{t}"])
            cubic = sum((7-t)*r[f"t{t}"] for t in range(2, 7))
            self.assertGreaterEqual(old["tail90_2520"], 210*cubic)

    def test_three_edge_star(self):
        # x > 2**53. Use integers for every cutoff and primality check.
        x, u = 9_421_384_958_864_761, 1566
        n = 9_417_735_553_397_999
        p, q = 97_063_819, 2_452_831
        left = [1973, 49177, p]
        right = [61949, 61979, q]
        self.assertTrue(u**5 <= x < (u+1)**5)
        self.assertEqual(p*p, x)
        self.assertEqual((prod(left), prod(right)), (n, n+2))
        self.assertLessEqual(n, x)
        for a in left+right:
            self.assertTrue(u < a <= isqrt(x))
            self.assertTrue(all(a % d for d in range(2, isqrt(a)+1)))
        edges = list(permutations(left+right, 2))
        large = {(a, b) for a, b in edges if a*b*(u+1) > x+2}
        tail = {(a, b) for a, b in edges if (a*b)**10 > x**9}
        self.assertEqual(large, {(p, b) for b in right} | {(b, p) for b in right})
        self.assertEqual(tail, {(p, q), (q, p)})
        self.check_start(x, u, n, left, right, tail)
        self.assertEqual(24*Fraction(1, 12) + 4*Fraction(1, 6) + 2*rate(6), 5)

    def test_examples(self):
        self.check_start(10**5, 10, 39917, [179, 223], [11, 19, 191],
                         {(179, 191), (223, 191), (191, 179), (191, 223)})
        self.check_start(10**5, 10, 90761, [11, 37, 223], [17, 19, 281],
                         {(223, 281), (281, 223)})

    def test_thresholds(self):
        for x, old, quarter, shared, full, original, mixed in allowances():
            self.assertLess(old, quarter)
            self.assertLessEqual(quarter, shared)
            self.assertLess(shared, full)
            self.assertLess(original[1], quarter)
            self.assertGreater(mixed[0], full)


if __name__ == "__main__":
    if "--table" in sys.argv:
        sys.argv.remove("--table")
        print("x second_twelfth quarter shared full original mixed (%)")
        for x, *cols in allowances():
            print(x, *map(percent, cols))
    unittest.main()
