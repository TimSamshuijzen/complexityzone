"""Cross-check the truncated sweeps, the sharp rectangles and both allowances."""

import sys
import unittest
from collections import Counter
from fractions import Fraction
from itertools import combinations_with_replacement, permutations
from math import gcd, isqrt, prod

from reflected_twins import fifth, primes_to
from test_reflected_twins import table
from test_shared_credit import allowances, rate
from test_signed_tail import cutoff, percent, read_data


PAY = [0, 0] + [int(12*rate(k)) for k in range(2, 7)]
BASE = Fraction(17, 1250)


def bounds(left, right, upper):
    size = len(left)
    a, b = left.count(1), right.count(1)
    c, d = left.count(3), right.count(3)

    def meet(l, r):
        return min(l, r) if upper else max(0, l+r-size)

    six = meet(c, d)
    bonus = meet(a, b) + meet(a, size-d) + meet(size-c, b)
    return six, 3*size + bonus + 11*six


def direct(x):
    """Solve each orientation by CRT, then divide the cofactors directly."""
    y, u, cut = isqrt(x), fifth(x), cutoff(x, 9, 10)
    primes = primes_to(y)
    wheel = prod(p for p in primes if p <= u)
    late = [p for p in primes if p*y > cut]
    z = isqrt((x+2)//(cut//y+1))
    out = Counter(x=x, z=z)

    def label(m, p):
        # Remove p once. Count all the *distinct* trial factors of m.
        factors = {p}
        a = m//p
        for r in primes:
            if r*r > a:
                break
            if a % r == 0:
                factors.add(r)
                while a % r == 0:
                    a //= r
        if 1 < a <= y:
            factors.add(a)
        return len(factors)

    # n = 6j+5. The right-hand prime divides 6j+7.
    for p in late:
        a = -5*pow(6, -1, p) % p
        for q in late:
            if p == q or p*q <= cut:
                continue
            j = a+p*((-7-6*a)*pow(6*p, -1, q) % q)
            left, right = [], []
            can_one = can_three = 0
            for n in range(6*j+5, x+1, 6*p*q):
                if gcd(n*(n+2), wheel) != 1:
                    continue
                can_one += (n in (p, p*p) or n > p*y or
                            n+2 in (q, q*q) or n+2 > q*y)
                can_three += n > p*(u+1)**2 or n+2 > q*(u+1)**2
                left.append(label(n, p))
                right.append(label(n+2, q))
                out[f"t{left[-1]+right[-1]}"] += 2
            if not left:
                continue
            out["double_cells"] += 2*(len(left) == 2)
            for t, key, size in ((1, "extra_ones", can_one), (3, "extra_six", can_three)):
                both = left.count(t) + right.count(t)
                out[key] += 2*(max(0, both-size) - max(0, both-len(left)))
            for name in ("low", "high"):
                six, total = bounds(left, right, name == "high")
                out[f"six_{name}"] += 2*six
                out[f"{name}12"] += 2*total
    return out


def comparisons():
    for w, r, a in zip(table("marginal_credit.csv"), table("shared_credit.csv"),
                       allowances(), strict=True):
        x, _, _, shared, full, original, mixed = a
        scale = 12*r["R"]
        low = BASE + Fraction(w["low12"], scale)
        high = BASE + Fraction(w["high12"], scale)
        kept = low + Fraction(11*(r["t6"]-w["six_low"]), scale)
        yield x, shared, low, kept, full, high, original, mixed


class MarginalCredit(unittest.TestCase):
    def test_truncated_criteria(self):
        for x in (243, 244, 5**5-1, 5**5, 5**5+1, 10**4, 10**5, 11**5-2):
            u, y = fifth(x), isqrt(x)
            primes = primes_to(y)
            wheel = prod(primes_to(u))
            kinds = set()
            for p in primes:
                if p**5 <= x**2:
                    continue
                z = isqrt((x+2)//p)
                for m in range(p, x+3, p):
                    if gcd(m, wheel) != 1:
                        continue
                    hits = [r for r in primes if m % r == 0]
                    r = hits[0] if hits[0] <= z else z+1
                    window = m in (p, p*p) or p*y < m
                    one = int(window) - int(window and p*r*r <= m)
                    three = int(p*r*r < m)
                    self.assertEqual(len(hits), 2-one+three)
                    if m == p*hits[0]**2:
                        self.assertEqual(len(hits), 2)
                        kinds.add("repeated")
                    if m == p*p:
                        self.assertEqual(len(hits), 1)
                        kinds.add("square")
            if x == 10**5:
                self.assertEqual(kinds, {"repeated", "square"})

    def test_rectangles_are_sharp(self):
        for size in range(6):
            labels = list(combinations_with_replacement((1, 2, 3), size))
            for left in labels:
                for right in labels:
                    lo, hi = bounds(left, right, False), bounds(left, right, True)
                    for order in set(permutations(right)):
                        ts = [a+b for a, b in zip(left, order)]
                        observed = ts.count(6), sum(PAY[t] for t in ts)
                        for l, v, h in zip(lo, observed, hi):
                            self.assertLessEqual(l, v)
                            self.assertLessEqual(v, h)
                        self.assertLessEqual(lo[1]+11*(observed[0]-lo[0]), observed[1])
                        if order == right:
                            self.assertEqual(observed, hi)
                        if order == right[::-1]:
                            self.assertEqual(observed, lo)

    def test_oriented_crt(self):
        records = table("marginal_credit.csv")
        for w in records:
            if w["x"] <= 10**6 or w["x"] == 10**8:
                result = direct(w["x"])
                self.assertEqual({key: result[key] for key in w}, w)

    def test_full_scan(self):
        records = table("marginal_credit.csv")
        self.assertEqual(len(records), 19)
        for w, r, signed, comp in zip(records, table("shared_credit.csv"), read_data(),
                                      comparisons(), strict=True):
            x, shared, low, kept, full, high, original, mixed = comp
            self.assertEqual((w["x"], r["x"], signed["x"]), (x, x, x))
            cut = cutoff(x, 9, 10)
            self.assertEqual(signed["cut90"], cut)
            self.assertEqual(w["z"], isqrt((x+2)//(cut//isqrt(x)+1)))
            for t in range(2, 7):
                self.assertEqual(w[f"t{t}"], r[f"t{t}"])
            self.assertLessEqual(w["six_low"], r["t6"])
            self.assertLessEqual(r["t6"], w["six_high"])
            balance = sum((4-t)*r[f"t{t}"] for t in range(2, 7))
            self.assertGreater(balance, 0)
            self.assertGreaterEqual(12*r["R"]*(kept-shared), balance)
            self.assertTrue(shared < low <= kept <= full <= high)
            self.assertLess(original[1], low)
            self.assertGreater(mixed[0], high)
            self.assertLessEqual(w["six_low"]+w["extra_six"], r["t6"])
            refined = low + Fraction(11*w["extra_six"]+w["extra_ones"], 12*r["R"])
            self.assertTrue(low <= refined <= full)
            self.assertLessEqual(kept + Fraction(w["extra_ones"], 12*r["R"]), full)
            if x == 10**8:
                self.assertEqual((w["extra_six"], w["extra_ones"]), (4, 20))
                self.assertEqual(refined, full)
            if x <= 5*10**7:
                self.assertEqual(low, high)
            if x == 10**10:
                self.assertEqual((w["six_low"], r["t6"], w["six_high"]),
                                 (577870, 583986, 587758))
                self.assertEqual(12*r["R"]*(full-BASE), 37739420)
                self.assertEqual(12*r["R"]*(refined-BASE), 37670012)
                self.assertEqual(12*r["R"]*(kept-BASE)+w["extra_ones"], 37728510)


if __name__ == "__main__":
    if "--table" in sys.argv:
        sys.argv.remove("--table")
        print("x shared lower kept-six full upper original filtered (%)")
        for x, *cols in comparisons():
            print(x, *map(percent, cols))
    unittest.main()
