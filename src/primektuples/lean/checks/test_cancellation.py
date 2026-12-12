"""Independent product-model and direct trial checks for cancellation.py."""
import csv
import itertools
from math import prod
from pathlib import Path
import unittest

import numpy as np

from cancellation import basis, kernel, levels, profiles, rough_mean, trial_blocks
from mixed import PCT
from survival import primes_through
from test_mixed import factors


def root_value(n, family):
    # Evaluate the orthogonal basis itself, independently of the expanded coefficients.
    J = sum(prod(1/(p-2) for p in ps) for ps in family.values())
    return sum(prod(-1 if n % p == 0 else 1/(p-2) for p in ps)
               for ps in family.values())/J


class CancellationTests(unittest.TestCase):
    def test_product_model(self):
        primes = primes_through(19)[1:]
        L, H = basis(7), basis(19)
        j, lo = kernel(L)
        k, hi = kernel(H)
        stats = np.zeros(8)
        for mask in itertools.product((False, True), repeat=len(primes)):
            n = prod(p for p, hit in zip(primes, mask) if hit)
            prob = prod((1 if hit else p-2)/(p-1) for p, hit in zip(primes, mask))
            x, y = root_value(n, L), root_value(n, H)
            self.assertAlmostEqual(x, sum(v for d, v in lo.items() if n % d == 0))
            self.assertAlmostEqual(y, sum(v for d, v in hi.items() if n % d == 0))
            stats += prob*np.array([x, y, x*x, y*y, x*y, (2*y-x)**2,
                                    y*int(all(n % p for p in [3, 5, 7])),
                                    y*y*int(n % 3 == 0)])
        # A hit at 3 cancels every pair d, 3d except the unpaired boundary.
        boundary = sum(prod(1/(p-2) for p in ps) for d, ps in H.items()
                       if d % 3 and 3*d > 19)
        np.testing.assert_allclose(stats, [1/j, 1/k, 1/j, 1/k, 1/k, 1/j,
                                           rough_mean(H, 7), boundary/(2*k*k)], atol=1e-13)

    def test_trial_blocks_and_moments(self):
        P = 101
        primes = primes_through(P)
        B, D = 7, 29
        L, H = basis(B), basis(D)
        for side in (0, 1):
            direct = []
            expected = np.zeros((len(PCT), D+2, 8))
            for p, q in zip(primes[2:], primes[3:]):
                for a in range(p*p-2, q*q-2):
                    fs = factors(a+2*side)
                    if len(fs) < 2:
                        continue
                    rank = sum(fs[0]**100 > p**k for k in PCT)
                    if not rank:
                        continue
                    b = a+2-2*side
                    direct.append((b, rank))
                    if b <= D:
                        expected[:rank, 0, 0] += 1
                        expected[:rank, 0, 1] += 1/np.log(b)
                        expected[:rank, 0, 7] += int(len(factors(b)) == 1)
                        continue
                    u, v = root_value(b, L), root_value(b, H)
                    expected[:rank, min(factors(b)[0], D+1)] += [
                        1, 1/np.log(b), u, v, u*u, u*v, v*v, 0]
            actual = [pair for b, r in trial_blocks(P, side, block=31) for pair in zip(b, r)]
            self.assertEqual(sorted(actual), sorted(direct))
            np.testing.assert_allclose(profiles(P, side, B, D), expected, atol=1e-11)

    def test_levels(self):
        for P in [101, 1009, 3163, 9973, 31607, 100003]:
            B, D = levels(P)
            self.assertTrue(B**4 <= P < (B+1)**4)
            self.assertTrue(D**9 <= P**4 < (D+1)**9)

    def test_direct_factorization_totals(self):
        # Two independent calculations of the rough composite part. The
        # factorization file has separate rows rounded to nine decimal places.
        with Path(__file__).with_name('cancellation.csv').open() as source:
            main = {(r['P'], r['side'], r['pct'], r['y']): r for r in csv.DictReader(source)}
        with Path(__file__).with_name('cancellation_factors.csv').open() as source:
            rows = list(csv.DictReader(source))
        for side in ('CP', 'PC'):
            group = [r for r in rows if r['side'] == side]
            prime, = [r for r in group if int(r['omega_total']) == 1]
            ref = main[prime['P'], side, prime['pct'], prime['y']]
            self.assertEqual(int(prime['count']), int(ref['prime']))
            self.assertEqual(sum(int(r['count']) for r in group),
                             int(ref['trials'])-int(ref['small_count']))
            composites = [r for r in group if int(r['omega_total']) >= 2]
            self.assertAlmostEqual(sum(float(r['net']) for r in composites),
                                   float(ref['rough_composite']), delta=1e-8)


if __name__ == '__main__':
    unittest.main()
