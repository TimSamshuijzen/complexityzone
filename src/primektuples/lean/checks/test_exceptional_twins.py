"""Cross-check exceptional_twins.csv without the event-based counter.

The default test checks every pair (x,p) in the first decade. Pass
--witnesses to also sieve ordinary start intervals independently at
all six recorded fifth-root peaks. Requires only the standard library.
"""

from csv import DictReader
from math import isqrt
from pathlib import Path
import sys
import unittest


def primes(n):
    return [p for p in range(2, n + 1) if all(p % q for q in range(2, isqrt(p) + 1))]


def counts_at(x, p):
    """Count surviving starts in blocks, before and after the prime p."""
    smaller = primes(p - 1)
    before = after = 0
    size = 1 << 19
    for start in range(0, x + 1, size):
        n = min(size, x + 1 - start)
        ok = bytearray(b"\1") * n

        def remove(q):
            for h in (0, 2):
                first = (-start - h) % q
                ok[first::q] = bytes(len(range(first, n, q)))

        for q in smaller:
            remove(q)
        before += ok.count(1)
        remove(p)
        after += ok.count(1)
    return before - after, after


with Path(__file__).with_name("exceptional_twins.csv").open(newline="") as stream:
    peaks = {(int(r["start"]), r["band"]):
             tuple(int(r[key]) for key in ("x", "p", "deletions", "survivors"))
             for r in DictReader(stream)}

full = "--witnesses" in sys.argv
if full:
    sys.argv.remove("--witnesses")


class TestTwinPeaks(unittest.TestCase):
    def test_first_decade(self):
        trial = primes(isqrt(99_999))
        left = dict.fromkeys(trial, 0)
        lost = left.copy()
        maxima = [(0, 0, 0, 1)] * 2
        for x in range(100_000):
            for p in trial:
                if x % p == 0 or (x + 2) % p == 0:
                    lost[p] += 1
                    break
                left[p] += 1
            if x < 10_000:
                continue
            for p in trial:
                if p*p > x:
                    break
                if p < 5:
                    continue
                for b in range(1 + (p**5 > x)):
                    _, q, d, r = maxima[b]
                    if p * lost[p] * r > q * d * left[p]:
                        maxima[b] = (x, p, lost[p], left[p])
        self.assertEqual(maxima, [peaks[10_000, band] for band in ("all", "fifth")])

    @unittest.skipUnless(full, "use --witnesses for the large independent sieves")
    def test_witnesses(self):
        for (_, band), (x, p, d, r) in peaks.items():
            if band == "fifth":
                with self.subTest(x=x, p=p):
                    self.assertLessEqual(p*p, x)
                    self.assertLess(x, p**5)
                    self.assertEqual(counts_at(x, p), (d, r))


if __name__ == "__main__":
    unittest.main()
