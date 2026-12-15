"""Check the product bounds using direct integer divisibility and all eight lines."""
from collections import defaultdict
from csv import DictReader
from fractions import Fraction
from itertools import permutations
from math import isqrt
from pathlib import Path
import sys
import unittest

from test_conditioned_twins import primes, reference, rows as previous


with Path(__file__).with_name("product_gains.csv").open(newline="") as stream:
    samples = [{key: int(value) for key, value in row.items()} for row in DictReader(stream)]


def min_factor(n):
    return next((d for d in range(2, isqrt(n)+1) if n % d == 0), n)


def probe(n, p, q, u, y):
    detected = {p, q}
    capacity = 0
    for m in (n, n+2):
        for d in (p, q):
            if m % d == 0:
                m //= d
        first = min_factor(m)
        tail = m // first
        if u < first <= y:
            detected.add(first)
        if tail > 1 and min_factor(tail) == tail:
            if u < tail <= y:
                detected.add(tail)
        else:
            power = u+1
            while power <= tail:
                capacity += 1
                power *= u+1
    return detected, capacity


def gain(a, m):
    # Evaluate all eight lines and subtract the cubic credit.
    return (max((2520//(k*(k+1)))*((2*k+1)*a-m) for k in range(1,9))
            - 210*(7*a-m))


def direct(x):
    y = isqrt(x)
    u = max(i for i in range(y+1) if i**5 <= x)
    ps = list(primes(y))
    small = [p for p in ps if p <= u]
    trials = [p for p in ps if p > u]
    cells = defaultdict(lambda: [0, 0, 0, 0, True])
    count = 0
    for n in range(x+1):
        m = n*(n+2)
        if any(m % p == 0 for p in small):
            continue
        count += 1
        hits = {p for p in trials if m % p == 0}
        for p, q in permutations(hits, 2):
            known, b = probe(n, p, q, u, y)
            if not (known <= hits and len(hits) <= len(known)+b):
                raise AssertionError((x, n, p, q))
            cell = cells[p,q]
            cell[0] += 1
            cell[1] += len(hits)
            cell[2] += len(known)
            cell[3] += b
            for member in (n, n+2):
                cofactor = member
                for d in (p, q):
                    if member % d == 0:
                        cofactor //= d
                cell[4] &= cofactor < (u+1)**3
    unresolved = capacity = three = large = exact = certified = adaptive = 0
    short_large = exact_large = 0
    for (p,q), (a,m,l,b,short) in cells.items():
        # Direct minimum over the interval, without the projection formula.
        lower = min(gain(a,v) for v in range(l,l+b+1))
        unresolved += b > 0
        capacity += b
        three += max(0, 210*(3*a-m), 84*(m-4*a))
        if p*q*(u+1) > x+2:
            large += lower
            if short:
                short_large += lower
            if b == 0:
                exact_large += lower
        if b == 0:
            exact += lower
        certified += lower
        adaptive += gain(a,m)
    return dict(x=x, u=u, R=count, cells=len(cells), unresolved=unresolved,
                capacity=capacity, three2520=three, shortLarge2520=short_large,
                exactLarge2520=exact_large, large2520=large, exact2520=exact,
                certified2520=certified, adaptiveGain2520=adaptive)


def gap(row, old, key="certified2520"):
    return (reference(row["x"], False)
            - Fraction(old["cubic12"]*210+row[key], 2520*row["R"]))


class ProductTests(unittest.TestCase):
    def test_direct(self):
        for row in samples:
            if row["x"] <= 10**6:
                self.assertEqual(row, direct(row["x"]))

    def test_bounds(self):
        self.assertEqual(len(samples), 19)
        self.assertEqual(len(samples), len(previous))
        for row, old in zip(samples, previous):
            for key in ("x", "u", "R"):
                self.assertEqual(row[key], old[key])
            full = row["adaptiveGain2520"]
            lower = row["certified2520"]
            self.assertEqual(full, old["adaptive2520"]-210*old["cubic12"])
            self.assertLessEqual(row["three2520"], full)
            self.assertLessEqual(row["shortLarge2520"], row["exactLarge2520"])
            self.assertLessEqual(row["exactLarge2520"], min(row["exact2520"], row["large2520"]))
            self.assertLessEqual(row["exact2520"], lower)
            self.assertLessEqual(row["large2520"], lower)
            self.assertLessEqual(lower, full)
            self.assertLessEqual(full-lower, 210*row["capacity"])
            self.assertLessEqual(gap(row, old), Fraction(1,25))
            self.assertLess(gap(row, old, "exactLarge2520"), 0)
            self.assertLessEqual(gap(row, old, "shortLarge2520"), Fraction(1,25))


if __name__ == "__main__":
    if "--table" in sys.argv:
        sys.argv.remove("--table")
        print("x short_large exact_large exact large certified gain three captured residual_gap (%)")
        for row, old in zip(samples, previous):
            parts = [Fraction(row[key+"2520"], 2520*row["R"]) for key in
                     ("shortLarge", "exactLarge", "exact", "large", "certified",
                      "adaptiveGain", "three")]
            values = [*parts, parts[4]/parts[5], gap(row,old)]
            print(row["x"], *(f"{float(100*v):.5f}" for v in values))
    unittest.main()
