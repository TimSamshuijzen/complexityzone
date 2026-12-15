"""Check signed product regions and the deletion of same-member starts.

--cuts gives the exact input to product_gains 10 --tails.
--table prints the endpoints with certified reference rounding.
"""
from bisect import bisect_right
from collections import defaultdict
from csv import DictReader
from fractions import Fraction
from itertools import permutations
from math import isqrt
from pathlib import Path
import sys
import unittest

from test_conditioned_twins import primes, reference, rows
from test_product_gains import probe, samples


def cutoff(x, a, b):
    lo, hi = 1, x
    power = x**a
    while hi-lo > 1:
        mid = (lo+hi)//2
        if mid**b <= power:
            lo = mid
        else:
            hi = mid
    return lo


def inputs():
    for row in rows:
        x = row["x"]
        yield x, cutoff(x,22,25), cutoff(x,9,10)


def read_data():
    with Path(__file__).with_name("signed_tail.csv").open(newline="") as stream:
        return [{key: int(v) for key,v in row.items()} for row in DictReader(stream)]


def model(ps, cut, scale=10**20):
    """Enclose the sum of f_p f_q (5-L+f_p+f_q)/12 above cut.

    Sum only q>p and double. Two suffix sums per rounding direction
    give a linear number of integer multiplications after bisection.
    """
    down = [2*scale//p for p in ps]
    up = [(2*scale+p-1)//p for p in ps]
    if sum(up) >= 5*scale:
        raise ValueError("the coefficient must stay nonnegative")

    def bound(values, total):
        suffix = [0]*(len(ps)+1)
        squares = [0]*(len(ps)+1)
        for i in reversed(range(len(ps))):
            suffix[i] = suffix[i+1]+values[i]
            squares[i] = squares[i+1]+values[i]**2
        mass = 0
        for i,p in enumerate(ps):
            j = max(i+1, bisect_right(ps, cut//p))
            mass += values[i]*((5*scale-total+values[i])*suffix[j]+squares[j])
        return Fraction(mass, 6*scale**3)

    return bound(down, sum(up)), bound(up, sum(down))


def credit(a, m, resolved):
    if not a:
        return 0
    lines = range(1,9) if resolved else [3]
    return max((2520//(k*(k+1)))*((2*k+1)*a-m) for k in lines)


def direct(x, cut88, cut90):
    y = isqrt(x)
    u = cutoff(x,1,5)
    ps = list(primes(y))
    prior = [p for p in ps if p <= u]
    trials = [p for p in ps if p > u]
    cells = defaultdict(list)
    r = 0
    for n in range(x+1):
        m = n*(n+2)
        if any(m % p == 0 for p in prior):
            continue
        r += 1
        hits = [p for p in trials if m % p == 0]
        for p,q in permutations(hits,2):
            big = p*q*(u+1) > x+2
            forced = big and (n%(p*q) == 0 or (n+2)%(p*q) == 0)
            _, capacity = probe(n,p,q,u,y)
            cells[p,q].append((len(hits),forced,capacity))
    total = tail88 = tail90 = change = short_change = forced = 0
    for (p,q), cell in cells.items():
        big = p*q*(u+1) > x+2
        resolved = big and all(b == 0 for _,_,b in cell)
        full = credit(len(cell), sum(t for t,_,_ in cell), resolved)
        keep = [t for t,remove,_ in cell if not remove]
        diff = full-credit(len(keep), sum(keep), resolved)
        forced += len(cell)-len(keep)
        total += full
        if p*q > cut88:
            tail88 += full
        if p*q > cut90:
            tail90 += full
        else:
            short_change += diff
        change += diff
    return dict(x=x, cut88=cut88, cut90=cut90, R=r, forced=forced,
                total2520=total, tail88_2520=tail88, tail90_2520=tail90,
                change2520=change, shortChange2520=short_change)


def profile(row, old):
    x, r = row["x"], row["R"]
    ps = [p for p in primes(isqrt(x)) if p**5 > x]
    full = reference(x,False)-1+Fraction(old["F1"],r)-Fraction(row["total2520"],2520*r)
    vals = [full]
    for tag in ("88","90"):
        low, high = model(ps,row["cut"+tag])
        assert low <= high and high-low < Fraction(1,10**13)
        score = Fraction(row["tail"+tag+"_2520"],2520*r)
        vals.extend([(low-score, high-score), (full-high+score, full-low+score)])
    delta = Fraction(row["shortChange2520"],2520*r)
    vals.append(tuple(v+delta for v in vals[-1]))
    return vals


class SignedTests(unittest.TestCase):
    def test_direct(self):
        for row in read_data():
            if row["x"] <= 10**6:
                self.assertEqual(row, direct(row["x"],row["cut88"],row["cut90"]))

    def test_model(self):
        ps = [p for p in primes(100) if p > 6]
        f = {p: Fraction(2,p) for p in ps}
        mass = sum(f.values())
        for cut in (0, 1000, 3981, 9000):
            exact = sum((f[p]*f[q]*(5-mass+f[p]+f[q])/12
                         for p,q in permutations(ps,2) if p*q > cut), Fraction())
            lo,hi = model(ps,cut)
            self.assertLessEqual(lo,exact)
            self.assertLessEqual(exact,hi)

    def test_credits(self):
        data = read_data()
        self.assertEqual(len(data),19)
        for row,old,prior,expected in zip(data,rows,samples,inputs()):
            self.assertEqual((row["x"],row["cut88"],row["cut90"]),expected)
            self.assertEqual(row["R"],old["R"])
            self.assertEqual(row["total2520"],(5*old["F2"]-old["F3"])*210
                             +prior["exactLarge2520"])
            for key in ("change2520","shortChange2520"):
                self.assertLessEqual(abs(row[key]),2*2520*row["forced"])
            self.assertLessEqual(0,row["tail90_2520"])
            self.assertLessEqual(row["tail90_2520"],row["tail88_2520"])
            full,t88,s88,t90,s90,mixed = profile(row,old)
            self.assertLess(full,0)
            self.assertGreater(full+Fraction(row["change2520"],2520*row["R"]), Fraction(1,25))
            self.assertLess(t90[1],0)
            tail_change = Fraction(row["change2520"]-row["shortChange2520"],2520*row["R"])
            self.assertGreater(t90[0]+tail_change,0)
            self.assertLess(t90[1]+tail_change,Fraction(12,1000))
            if row["x"] >= 5*10**6:
                self.assertGreater(s90[0],Fraction(17,1250))
            for t,s in ((t88,s88),(t90,s90)):
                self.assertEqual(t[0]+s[1],full)
                self.assertEqual(t[1]+s[0],full)
            self.assertLessEqual(mixed[1]-s90[1],Fraction(2*row["forced"],row["R"]))


def percent(v):
    if isinstance(v,tuple):
        a,b = map(percent,v)
        if a != b:
            raise ValueError("insufficient precision for printing")
        return a
    return f"{round(10**7*v)/10**5:.5f}"


if __name__ == "__main__":
    if "--cuts" in sys.argv:
        for record in inputs():
            print(*record)
        sys.exit()
    if "--table" in sys.argv:
        sys.argv.remove("--table")
        print("x full tail88 short88 tail90 short90 mixedShort90 mixedTail90 mixedFull forced/R (%)")
        for r,old in zip(read_data(),rows):
            vals = profile(r,old)
            tail_change = Fraction(r["change2520"]-r["shortChange2520"],2520*r["R"])
            vals.append(tuple(v+tail_change for v in vals[3]))
            vals.append(vals[0]+Fraction(r["change2520"],2520*r["R"]))
            print(r["x"],*map(percent,vals),percent(Fraction(r["forced"],r["R"])))
    unittest.main()
