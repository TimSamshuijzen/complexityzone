"""Check both arithmetic orientations and the finite transfers."""
import csv
from io import StringIO
from itertools import product
from math import comb, gcd, isqrt, log, prod
from pathlib import Path
import unittest

from central_divisors import TIERS, classify, output, power_floor, run
from test_mixed import factors
from test_proper_products import squarefree_divisors


class CentralTests(unittest.TestCase):
    def test_exact_thresholds(self):
        for x in (10000, 100000, 10**7):
            self.assertEqual(power_floor(x, 5000), isqrt(x))
        for u, v, t in TIERS:
            self.assertLessEqual(u, v)
            self.assertLess(2*u + 13*v, 80000)
            self.assertLess(64*u + 325*v, 2070000)
            self.assertLess(389*u + 468*t, 2070000)
        tiers = [(3, 10, 5), (7, 7, 3)]
        self.assertEqual(classify(3, 11, 7, 5, tiers), "small_prime")
        self.assertEqual(classify(11, 3, 7, 5, tiers), "unequal_left")
        self.assertEqual(classify(9, 3, 7, 5, tiers), "extra")

    def test_crt_and_rounded_counts(self):
        x = 170
        for m in range(2, 35):
            for l in range(3, 42, 2):
                direct = [n for n in range(x+1, 2*x+1) if n % m == 0 and (n+2) % l == 0]
                if gcd(m, l) > 1:
                    self.assertFalse(direct)
                else:
                    a = -2*pow(m, -1, l) % l
                    self.assertEqual(direct, [n for n in range(x+1, 2*x+1)
                                              if n % (m*l) == m*a])
                    self.assertLess(abs(len(direct)-x/(m*l)), 1)

    def test_block_errors(self):
        for hits in product(range(8), repeat=3):
            u, err = [], []
            for b, j in zip(hits, (0, 2, 4)):
                u.append(sum((-1)**i*comb(b, i) for i in range(j+1)))
                err.append(comb(b, j+1))
            cost = prod(u)-int(not any(hits))
            self.assertGreaterEqual(cost, 0)
            self.assertLessEqual(cost, sum(err[i]*prod(u[:i]+u[i+1:]) for i in range(3)))

    def test_extra_residue_phase(self):
        for m, l, w in product(range(2, 13), range(2, 12), range(1, 15)):
            if gcd(m, l) > 1 or gcd(m*l, w) > 1:
                continue
            for h, t in ((2, 0), (6, 3), (-4, 1)):
                a = next(i for i in range(l*w)
                         if (m*i+h) % l == 0 and (m*i-t) % w == 0)
                for j in (1, 3, 10, -7, w):
                    left = j*a
                    phase = -h*j*pow(m*w, -1, l)*w + t*j*pow(m*l, -1, w)*l
                    self.assertEqual((left-phase) % (l*w), 0)

    def test_many_positions(self):
        for v, g in [(50000, 1990), (51000, 1390), (52000, 770),
                     (53000, 135), (53200, 8)]:
            self.assertLess(15*v+25*g, 800000)
            self.assertLess(389*v+611*g, 20700000)
        # With z^2 < R, the two selected positions are unique and
        # deleting one of the others already leaves a product above R.
        R = 17
        for indices in product((1, 2, 3, 4, 5, 6, 11, 19, 31), repeat=5):
            d, e, *others = sorted(indices, reverse=True)
            z = prod(others)
            if z*z >= R:
                continue
            cutoff = max(R//z, (R*R)//(z*d))
            selected = d*z > R and e > cutoff
            expected = prod(indices) > R*R and all(prod(indices)//a > R for a in indices)
            self.assertEqual(selected, expected)
            if selected:
                self.assertGreater(e, max(others))

    def test_distinguished_small_factor(self):
        # Use a wide interval here so there are several eligible primes.
        x = 1800
        L = log(x)
        cut = 83
        tested = set()
        for n in range(x+1, 2*x+1):
            fs = factors(n)
            if min(fs) <= 2 or len(set(fs)) < len(fs):
                continue
            eligible = [p for p in fs if p <= 19]
            if not eligible:
                continue
            tested.add(len(eligible))
            full = sum(sign*log(n//d)/L for d, sign in squarefree_divisors(n) if d > cut)
            result = 0
            for p in eligible:
                m = n//p
                b = 1/(1+sum(q <= 19 for q in factors(m)))
                result += b*sum(sign*((1-log(l)/L)*(l > cut) -
                                      (1-log(l)/L-log(p)/L)*(p*l > cut))
                                for l, sign in squarefree_divisors(m))
            fixed = sum(sign for d, sign in squarefree_divisors(n) if d > cut)
            self.assertAlmostEqual(result+(log(n)/L-1)*fixed, full)
        self.assertTrue({1, 2, 3} <= tested)

    def test_direct_and_archive(self):
        x = 10000
        stats = run(x, 8)
        direct = []
        for n in range(x+1, 2*x+1):
            fs = factors(n)+factors(n+2)
            if min(fs)**8 <= x or len(set(fs)) != len(fs):
                continue
            for d, w in squarefree_divisors(n):
                for e, v in squarefree_divisors(n+2):
                    if d < n and e < n+2 and min(d, e)**100 > x**49:
                        direct.append(w*v*log(n//d)*log((n+2)//e))
        self.assertEqual(len(direct), stats["all"][0])
        self.assertAlmostEqual(sum(direct), stats["all"][2])
        for i in range(4):
            self.assertAlmostEqual(stats["all"][i],
                                   sum(row[i] for k, row in stats.items() if k != "all"))
        buffer = StringIO()
        output(csv.writer(buffer, lineterminator="\n"), endpoints=(10**5,))
        archive = Path(__file__).with_name("central_divisors.csv").read_text()
        self.assertEqual(buffer.getvalue(), archive[:archive.index("\n1000000,")+1])


if __name__ == "__main__":
    unittest.main()
