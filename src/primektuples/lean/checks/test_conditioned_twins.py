"""Independent ordered-pair checks and exact reference calculations.

Run with --table for signed percentages, --witnesses for large direct sieves.
"""
from collections import defaultdict
from csv import DictReader
from fractions import Fraction
from itertools import permutations
from math import isqrt
from pathlib import Path
import sys
import unittest


with Path(__file__).with_name("conditioned_twins.csv").open(newline="") as stream:
    rows = [{key: (float(s) if key.startswith("absolute_") else int(s))
             for key, s in r.items()} for r in DictReader(stream)]


def primes(y):
    sieve = bytearray(b"\1")*(y+1)
    for p in range(2, y+1):
        if sieve[p]:
            yield p
            sieve[p*p::p] = bytes(len(range(p*p, y+1, p)))


def reference(x, split=True):
    """D1,D2,D3 for the early primes, with a single common denominator."""
    d, a, b, c = 1, 0, 0, 0
    e, late = 1, 0
    for p in primes(isqrt(x)):
        if p**5 <= x:
            continue
        if not split or p**5 <= x*x:
            d, a, b, c = d*p, a*p+2*d, b*p+4*a, c*p+6*b
        else:
            e, late = e*p, late*p+2*e
    return (Fraction(12*d-12*a+5*b-c, 12*d)
            - Fraction(late*(6*d-4*a+b), 6*d*e))


def scores(cells):
    # Optimize by testing every possible line, independently of the floor rule.
    def score(data):
        mass, total = data
        return max((2520//(k*(k+1)))*((2*k+1)*mass-total) for k in range(1,9))
    return sum(map(score, cells.values()))


def direct(x):
    """Direct divisibility tests, all starts, both orientations of each pair."""
    ps = list(primes(isqrt(x)))
    prior = [p for p in ps if p**5 <= x]
    active = [p for p in ps if p**5 > x]
    early = {p for p in active if p**5 <= x*x}
    u = max(prior)
    while (u+1)**5 <= x:
        u += 1
    full, pool, typed, kept = (defaultdict(lambda: [0, 0]) for _ in range(4))
    r = f1 = f2 = f3 = left = split12 = removed = 0

    def add(cells, key, amount):
        cells[key][0] += 1
        cells[key][1] += amount

    for n in range(x+1):
        if any(n%p == 0 or (n+2)%p == 0 for p in prior):
            continue
        hits = [(p, h) for p in active for h in (0, 2) if (n+h)%p == 0]
        t = len(hits)
        a = sum(p in early for p, _ in hits)
        r += 1
        left += t == 0
        f1 += t
        f2 += t*(t-1)
        f3 += t*(t-1)*(t-2)
        split12 += (1-a)*(3-a)*(4-a) - 2*(t-a)*(2-a)*(3-a)
        for (p,h),(q,g) in permutations(hits,2):
            add(full, (p,q), t)
            if p not in early:
                continue
            add(pool, (p,q), a)
            add(typed, (p,q,h,g), a)
            if h == g and p*q*(u+1) > x+2:
                if n+h != p*q:
                    raise AssertionError("unexpected cofactor")
                removed += 1
            else:
                add(kept, (p,q,h,g), a)
    start = 2520*(r-f1)
    before = after = 0
    L = sum(2/p for p in active)
    for p,q in permutations(active,2):
        mass, total = full[p,q]
        remaining = L-2/p-2/q
        third = total-2*mass-remaining*mass
        correction = (5-remaining)*(mass-4*r/(p*q))
        before += abs(third)+abs(correction)
        after += abs(third-correction)
    return dict(x=x, u=u, early=len(early), late=len(active)-len(early), R=r,
                F1=f1, F2=f2, F3=f3, survivors=left, cubic12=12*r-12*f1+5*f2-f3,
                adaptive2520=start+scores(full), split12=split12,
                pooled2520=start+scores(pool), offsets2520=start+scores(typed),
                retained2520=start+scores(kept), removed=removed,
                absolute_before=before/(12*r), absolute_after=after/(12*r))


full = "--witnesses" in sys.argv
if full:
    sys.argv.remove("--witnesses")


class ConditionedTests(unittest.TestCase):
    @unittest.skipUnless(full, "large direct checks")
    def test_large_counts(self):
        from test_cubic_twins import direct as sieve_counts
        for row in rows:
            if row["x"] in (10**9, 10**10):
                self.assertEqual(sieve_counts(row["x"]),
                                 tuple(row[k] for k in ("R","F1","F2","F3","survivors")))

    def test_ordered_pairs(self):
        for row in rows[:7]:
            for key, val in direct(row["x"]).items():
                with self.subTest(x=row["x"], key=key):
                    self.assertAlmostEqual(row[key], val, places=9)

    def test_bounds(self):
        wanted = [m*10**k for k in range(4,10) for m in (1,2,5)] + [10**10]
        self.assertEqual([r["x"] for r in rows], wanted)
        for r in rows:
            self.assertLessEqual(r["cubic12"]*210, r["adaptive2520"])
            self.assertLessEqual(r["split12"]*210, r["pooled2520"])
            self.assertLessEqual(r["pooled2520"], r["offsets2520"])
            self.assertLessEqual(r["offsets2520"]-r["retained2520"], r["removed"]*2520)
            self.assertLessEqual(max(r["adaptive2520"], r["offsets2520"]), 2520*r["survivors"])
            self.assertLessEqual(r["absolute_after"], r["absolute_before"])

    def test_sample_margins(self):
        passes = 0
        for r in rows:
            x, den = r["x"], 2520*r["R"]
            adaptive = Fraction(r["adaptive2520"], den)
            retained = Fraction(r["retained2520"], den)
            self.assertLess(reference(x, False), adaptive)
            self.assertGreater(retained, Fraction(3, 1000))
            passes += reference(x) - retained <= Fraction(1, 100)
        self.assertEqual(passes, 8)

    def test_reference(self):
        # Direct ordered sums for the smallest band.
        x = rows[0]["x"]
        active = {p for p in primes(isqrt(x)) if p**5 > x}
        early = {p for p in active if p**5 <= x*x}
        value = 1-sum(Fraction(2,p) for p in active)
        for p in early:
            for q in active-{p}:
                k = 3 if q in early else 2
                mean = 1+(q in early)+sum(Fraction(2,r) for r in early-{p,q})
                value += Fraction(4,p*q)*(2*k+1-mean)/(k*(k+1))
        self.assertEqual(reference(x), value)


if __name__ == "__main__":
    if "--table" in sys.argv:
        sys.argv.remove("--table")
        print("x cubic adaptive split pooled offsets retained reference retained_gap offsets_gap adaptive_gap (%)")
        for r in rows:
            ref = reference(r["x"])
            values = [Fraction(r[k], r["R"]*(12 if k.endswith("12") else 2520))
                      for k in ("cubic12","adaptive2520","split12","pooled2520",
                                "offsets2520","retained2520")]
            print(r["x"], *(f"{float(100*v):.5f}" for v in
                  [*values,ref,ref-values[-1],ref-values[-2],reference(r['x'], False)-values[1]]))
    unittest.main()
