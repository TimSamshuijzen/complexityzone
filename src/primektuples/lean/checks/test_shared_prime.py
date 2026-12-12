"""Direct checks of four forms, the local averages and the saved row sums."""
import csv
from importlib.util import find_spec
from math import gcd, log, prod
from pathlib import Path
import unittest

import numpy as np

from survival import primes_through


def read(name):
    with Path(__file__).with_name(name+'.csv').open() as source:
        return list(csv.DictReader(source))


def brute(p, h, d, r):
    allowed = {n for n in range(r) if n and (p*n+h) % r}
    return r*sum((n+d) % r in allowed for n in allowed)/len(allowed)**2


@unittest.skipUnless(find_spec('numba'), 'Numba required for the segmented counter')
class SharedTests(unittest.TestCase):
    def test_local_average(self):
        for r in primes_through(47):
            for p in ((53,) if r == 2 else (r, 53)):
                values = [brute(p, 2, d, r) for d in range(r)]
                self.assertAlmostEqual(sum(values), r)
                for d, value in enumerate(values):
                    self.assertAlmostEqual(value, brute(p, -2, d, r))
            if r >= 5:
                for d in (1, 6, r):
                    measured = sum(brute(x, 2, d, r) for x in range(1, r))/(r-1)
                    base = 1-2/((r-1)*(r-2))
                    self.assertAlmostEqual(measured, base*(1+2/(r-3) if d % r == 0 else 1))

    def test_sieve_and_fft(self):
        from shared_prime import constants, predictions, ratios
        limit = 3001
        primes = primes_through(limit)
        single, four, average = products = constants(limit)
        for p, H in ((5, 1), (7, 5), (11, 72), (13, 101)):
            # Every prime divisor of d(pd-2)(pd+2) lies below limit.
            self.assertLess(p*H+2, limit)
            local, mean = ratios(p, H, np.asarray(primes), four, average)
            direct = {}
            for d in range(1, H):
                # Use direct residue counts at every possible exceptional
                # prime, with the generic ratio elsewhere.
                value = prod(brute(p, 2, d, r) if r <= 3 or r == p
                             or (d*(p*d-2)*(p*d+2)) % r == 0
                             else 1-4/(r-2)**2 for r in primes)
                direct[d] = value
                if d % 6:
                    self.assertEqual(value, 0)
                    continue
                self.assertAlmostEqual(value, local[d//6])
                expected = average*prod(1+2/(r-3) for r in primes[2:] if d % r == 0)
                self.assertAlmostEqual(mean[d//6], expected)
            for h in (2, -2):
                w = [single*(p-1)/(p-2)/(log(n)*log(p*n+h)) for n in range(p, p+H)]
                W, estimate, _ = predictions(p, p+H-1, h, np.asarray(primes), products)
                self.assertAlmostEqual(W, sum(w))
                actual = sum(x*y*direct[abs(j-i)] for i, x in enumerate(w)
                             for j, y in enumerate(w) if i != j)
                self.assertAlmostEqual(estimate, actual/W-W)

    def test_triangle(self):
        for H in range(1, 75):
            for a in range(1, H+1):
                frac = (H % a)/a
                actual = 2*sum(1-d/H for d in range(a, H, a))
                self.assertAlmostEqual(actual, H/a-1+a/H*frac*(1-frac))

    def test_unit_replacement(self):
        # The nonzero classes at each prime occur independently in the CRT.
        m = 5*7*11
        for b in (1, 6, 9):
            for t in (1, 19, 53, 400):
                units = [a for a in range(m) if gcd(a, m) == 1]
                observed = sum(len(range((2*pow(b*p, -1, m)) % m, t+1, m))
                               for p in units)
                expected = sum(gcd(j, m) == 1 for j in range(1, t+1))
                self.assertEqual(observed, expected)

    def test_archive(self):
        earlier = {(r['P'], r['side']): r for r in read('alignment') if r['u'] == '13'}
        new = read('shared_prime')
        self.assertEqual(len(new), len(earlier))
        for r in new:
            old = earlier[r['P'], r['side']]
            self.assertEqual((r['rows'], r['hits']), (old['rows'], old['PP']))
            self.assertAlmostEqual(float(r['distinct'])+float(r['diagonal']),
                                   float(r['variance']), places=8)
            self.assertAlmostEqual(float(r['distinct'])-float(r['local']),
                                   float(r['residual']), places=8)
            self.assertLessEqual(abs(float(r['residual'])), float(r['abs_residual'])+1e-8)
            self.assertLessEqual(abs(float(r['local'])-float(r['unit_avg'])),
                                 float(r['abs_local_minus_avg'])+1e-8)
