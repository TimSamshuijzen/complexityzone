"""Independent checks for the fixed-sieve cubic scan. Standard library only.

Run with --witnesses to re-sieve all recorded endpoints, including large ones.
"""
import csv
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from math import isqrt
from pathlib import Path
import sys
import unittest


with Path(__file__).with_name("cubic_twins.csv").open(newline="") as stream:
    rows = [{k: v if k == "kind" else int(v) for k, v in row.items()}
            for row in csv.DictReader(stream)]

full = "--witnesses" in sys.argv
if full:
    sys.argv.remove("--witnesses")


def primes(y):
    return [p for p in range(2, y + 1) if all(p % q for q in range(2, isqrt(p) + 1))]


def reference(active):
    """Exact elementary symmetric polynomials at 2/p with common denominator d."""
    d, a, b, c = 1, 0, 0, 0
    for p in active:
        d, a, b, c = p*d, p*a + 2*d, p*b + 2*a, p*c + 2*b
    return Fraction(12*d - 12*a + 10*b - 6*c, 12*d)


def moments(hist):
    return (sum(hist), *(sum(count * term(t) for t, count in enumerate(hist))
                         for term in (lambda t: t, lambda t: t*(t-1), lambda t: t*(t-1)*(t-2))),
            hist[0])


def recorded(row):
    return tuple(row[k] for k in ("R", "F1", "F2", "F3", "survivors"))


def direct_range(x, start_at, end_at):
    ps = primes(isqrt(x))
    bump = bytes([*range(1, 255), 255, 255])
    hist = [0]*12
    size = 1 << 22
    for lo in range(start_at, end_at, size):
        t = bytearray(min(size, end_at-lo))
        for p in ps:
            for h in (0, 2):
                start = (-lo-h) % p
                if p**5 <= x:
                    t[start::p] = b"\xff"*len(range(start, len(t), p))
                else:
                    t[start::p] = t[start::p].translate(bump)
        counts = [t.count(j) for j in range(len(hist))]
        assert sum(counts) + t.count(255) == len(t)
        for j, value in enumerate(counts):
            hist[j] += value
    return moments(hist)


def direct(x):
    """Sieve every integer n in [0,x] at this x, without the sweep or the wheel."""
    if x < 10**8:
        return direct_range(x, 0, x+1)
    edges = [i*(x+1)//4 for i in range(5)]
    with ProcessPoolExecutor(max_workers=4) as pool:
        parts = pool.map(direct_range, [x]*4, edges[:-1], edges[1:])
        return tuple(map(sum, zip(*parts)))


class CubicTests(unittest.TestCase):
    def test_recorded_bounds(self):
        for row in rows:
            x = row["x"]
            r, a, b, c, zero = recorded(row)
            self.assertEqual(row["cubic12"], 12*r - 12*a + 5*b - c)
            self.assertEqual(row["ordinary6"], 6*r - 6*a + 3*b - c)
            self.assertLessEqual(row["cubic12"], 12*zero)
            actual = Fraction(row["cubic12"], 12*r)
            self.assertGreater(actual, Fraction(56, 1000))
            expected = reference(p for p in primes(isqrt(x)) if p**5 > x)
            upper = Fraction(row["gap_upper_trillionths"], 10**12)
            self.assertLessEqual(expected - actual, upper)
            self.assertLess(upper, Fraction(57, 10000))
            if row["kind"] == "gap_bound":
                self.assertLess(upper - (expected - actual), Fraction(1, 10**7))
            self.assertEqual(row["last_outside_region"], 0)

    def test_first_decade(self):
        # Direct factor lists. Rebuild the histogram at every prime-power event.
        ps = primes(isqrt(99999))
        divisors = [[] for _ in range(100002)]
        for p in ps:
            for n in range(0, len(divisors), p):
                divisors[n].append(p)
        low, high, last = (1, 0), (-1, 0), 0
        events = {p**e for p in ps for e in (2, 5)}
        for x in range(10000, 100000):
            if x == 10000 or x in events:
                active = {p for p in ps if p**2 <= x < p**5}
                prior = {p for p in ps if p**5 <= x}
                ref = reference(active)
                hist = [0]*12
                starts = range(x+1)
            else:
                starts = (x,)
            for n in starts:
                factors = set(divisors[n] + divisors[n+2])
                if not prior.intersection(factors):
                    hist[len(active.intersection(factors))] += 1
            r, a, b, c, _ = moments(hist)
            value = Fraction(12*r - 12*a + 5*b - c, 12*r)
            low = min(low, (value, x))
            high = max(high, (ref-value, -x))
            if 6*r - 6*a + 3*b - c >= 0:
                last = x
        self.assertEqual((low[1], -high[1], last),
                         (rows[0]["x"], rows[1]["x"], rows[0]["last_ordinary_nonnegative"]))

    def test_direct_counts(self):
        for row in rows:
            if full or row["x"] < 10**6:
                with self.subTest(x=row["x"]):
                    self.assertEqual(direct(row["x"]), recorded(row))


if __name__ == "__main__":
    unittest.main()
