"""Direct tests of individual cofactor rows, local factors and table totals."""
from bisect import bisect_right
import csv
from importlib.util import find_spec
from math import gcd, isqrt, log, prod
from pathlib import Path
import unittest

import numpy as np

from survival import primes_through
from test_mixed import factors


def data(name):
    with Path(__file__).with_name(name+'.csv').open() as source:
        return list(csv.DictReader(source))


@unittest.skipUnless(find_spec('numba'), 'Numba required for the segmented counter')
class AlignmentTests(unittest.TestCase):
    def test_exact_rows(self):
        from alignment import tables, models, density
        P, pct = 173, 93
        primes = primes_through(P)
        cuts = ((2, 3), (3, 5), (5, 11))
        for side, (rows, counts, sums) in enumerate(tables(P, pct, cuts, 11, 59)):
            h = 2-4*side
            for i, (p, last) in enumerate(rows.tolist()):
                observed = np.zeros((len(cuts), 4))
                expected = np.zeros((len(cuts), 4))
                for n in range(p, P*P//p+2):
                    b = p*n+h
                    top = max(p*n, b)
                    w = primes[bisect_right(primes, isqrt(top))-1]
                    keep = top < P*P and p**100 > w**pct
                    self.assertEqual(keep, n <= last)
                    if not keep:
                        continue
                    f, g = factors(n), factors(b)
                    for j, (u, v) in enumerate(cuts):
                        if f[0] > u and g[0] > v:
                            observed[j, 2*(len(f)>1)+(len(g)>1)] += 1
                        U, V, S = density(u, v)
                        x, y = 1/log(n), p/(p-1)/log(b)
                        expected[j] += S*np.outer([x, U/S-x], [y, V-y]).ravel()
                np.testing.assert_array_equal(observed, counts[:, i])
                for j, (u, v) in enumerate(cuts):
                    np.testing.assert_allclose(models(rows, sums, u, v)[i],
                                               expected[j], atol=1e-11)

    def test_sieve_density(self):
        from alignment import density
        for u, v in ((2, 2), (3, 7), (5, 7), (7, 11)):
            a, b = prod(primes_through(u)), prod(primes_through(v))
            U, V, S = density(u, v)
            for h in (2, -2):
                count = sum(gcd(n, a) == gcd(13*n+h, b) == 1 for n in range(b))
                self.assertAlmostEqual(count/b, U*V)
                count = sum(gcd(n, b) == gcd(13*n+h, b) == 1 for n in range(b))
                self.assertAlmostEqual(count/b, S*V**2)

    def test_saved_prime_counts(self):
        from alignment import MIN_P
        old = {(r['P'], r['side']): int(r['mixed']) for r in data('mixed')
               if r['pct'] == '99'}
        omitted = {}
        for side, h in (('CP', 2), ('PC', -2)):
            total = 0
            primes = primes_through(101)
            for t, w in zip(primes[2:], primes[3:]):
                if t**99 >= MIN_P**100:
                    break
                for a in range(t*t-2, w*w-2):
                    c = a+int(side == 'PC')*2
                    f = factors(c)
                    if len(f) > 1 and f[0] <= MIN_P and f[0]**100 > t**99:
                        total += len(factors(c+h)) == 1
            omitted[side] = total
        rows = data('alignment')
        self.assertEqual(len(rows), 4*len(old))
        for row in rows:
            key = row['P'], row['side']
            self.assertEqual(int(row['PP'])+omitted[key[1]], old[key])
            for name in ('PP', 'PC', 'CP', 'CC'):
                bias = (int(row[name])-float(row['model_'+name]))/float(row['model_PP'])
                self.assertAlmostEqual(bias, float(row['bias_'+name]), places=8)
            diff = float(row['bias_CC'])-float(row['bias_PP'])
            self.assertAlmostEqual(diff, float(row['bias_CC_minus_PP']), places=8)
            self.assertLessEqual(abs(diff), float(row['L1_CC_minus_PP'])+1e-8)
            self.assertLessEqual(float(row['L1_CC_minus_PP']),
                                 sum(float(row['L1_'+s]) for s in ('RR', 'PR', 'RP'))+1e-8)
            variance = float(row['variance'])
            self.assertAlmostEqual(variance, float(row['diagonal'])+float(row['distinct']),
                                   places=8)
            self.assertLessEqual(float(row['L1_PP'])**2, variance+1e-8)
            self.assertGreaterEqual(float(row['diagonal']), 0)
