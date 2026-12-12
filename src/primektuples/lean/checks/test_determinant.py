"""Direct determinant solutions, finite model and old shift-average checks."""
import csv
from importlib.util import find_spec
from math import gcd, isqrt, log
from pathlib import Path
import unittest

import numpy as np

from test_mixed import factors


def data(name):
    with Path(__file__).with_name(name+'.csv').open() as source:
        return list(csv.DictReader(source))


@unittest.skipUnless(find_spec('numba'), 'Numba required for the fast counter')
class DeterminantTests(unittest.TestCase):
    def test_signed_gaps(self):
        from determinant import scores, correlations, blocks_through, larger_blocks
        from cancellation import trial_blocks
        P, count = 101, 57
        top = P*P+2*count
        table = scores(top, np.array(blocks_through(isqrt(top)), dtype=np.int64),
                       *larger_blocks(top//3))
        for side in (0, 1):
            trials = np.concatenate([v for v, _ in trial_blocks(P, side, exponents=(99,))])
            expected = np.zeros((2, count))
            for original in trials:
                c = int(original)-2+4*side
                p, q = factors(c)
                for j in range(count):
                    h = 2*(j+1)
                    b = p*q+(1-2*side)*h
                    if b <= 1:
                        continue
                    f = factors(b)
                    if len(set(f)) == 2:
                        r, s = sorted(t**f.count(t) for t in set(f))
                        self.assertEqual(r*s-p*q, (1-2*side)*h)
                        weight = 2*log(r)/log(b)
                        expected[1, j] += weight
                        if len(f) == 2:
                            expected[0, j] += weight
            np.testing.assert_allclose(correlations(trials, table, count, side),
                                       expected, atol=1e-12)

    def test_prime_divisors_of_gap(self):
        from determinant import predictions
        b = np.array([45, 99, 121, 325, 1173, 2201, 9601], dtype=np.int64)
        R = sum(1/log(t) for t in b)
        scale, ordinary, full, _ = predictions(101, b, 108)
        for j in range(108):
            h = 2*(j+1)
            ratio = 1.
            for p in set(factors(h))-{2}:
                ratio *= (p-1)/(p-2)
            self.assertAlmostEqual(scale[j]/scale[0], ratio)
            partial = total = 0.
            for t in b:
                for d in range(3, isqrt(t-1)+1, 2):
                    fs = factors(d)
                    if len(set(fs)) == 1 and gcd(d, h) == 1:
                        p = fs[0]
                        v = 2*log(d)*(p-1)/((p-2)*d*log(t/d)*log(t)*R)
                        total += v
                        if p == d:
                            partial += v
            self.assertAlmostEqual(ordinary[j], partial, places=12)
            self.assertAlmostEqual(full[j], total, places=12)

    def test_lines_against_direct_products(self):
        from determinant_lines import domains, line_counts
        from survival import primes_through
        P = 101
        prime = np.zeros(P*P, dtype=bool)
        prime[primes_through(P*P-1)] = True
        bases = np.array([2, 3, 5, 7], dtype=np.int64)
        for side in (0, 1):
            gap = 2-4*side
            count, both, sums = line_counts(*domains(P, side), gap, prime, bases)
            expected = np.zeros_like(sums)
            solutions = prime_solutions = 0
            primes = primes_through(P)
            for x, y in zip(primes[2:], primes[3:]):
                for a in range(x*x-2, y*y-2):
                    c = a+2*side
                    b = c+gap
                    for p in primes[2:]:
                        if p*p > c:
                            break
                        if c % p or p**100 <= x**99:
                            continue
                        q = c//p
                        for r in primes[1:]:
                            if r**5 > b**2:
                                break
                            if b % r or r**4 <= b:
                                continue
                            s = b//r
                            solutions += 1
                            pq, ps = int(prime[q]), int(prime[s])
                            prime_solutions += pq*ps
                            gq, gs = 1/log(q), 1/log(s)
                            for j, t in enumerate(bases):
                                gq *= t/(t-1) if q % t else 0
                                gs *= t/(t-1) if s % t else 0
                                expected[j] += 2*log(r)/log(b)*np.array(
                                    [pq*ps, pq*gs, gq*ps, gq*gs, (pq-gq)*(ps-gs)])
            self.assertEqual((count, both), (solutions, prime_solutions))
            np.testing.assert_allclose(sums, expected, atol=1e-12)

    def test_line_totals(self):
        intervals = {(r['P'], r['side']): r for r in data('two_block_intervals')
                     if r['left'] == '1/4' and r['right'] == '2/5'}
        rows = data('determinant_lines')
        self.assertEqual(len(intervals), 10)
        self.assertEqual(len(rows), 70)
        for r in rows:
            ref = intervals[r['P'], r['side']]
            self.assertEqual(r['both'], ref['prime_q'])
            self.assertAlmostEqual(float(r['PP']), float(ref['prime_score']), delta=2e-10)
            value = float(r['Pg'])+float(r['gP'])-float(r['gg'])+float(r['centered'])
            self.assertAlmostEqual(value, float(r['PP']), delta=3e-10)

    def test_twice_a_large_prime(self):
        rows = data('determinant')
        family = [r for r in rows if r['gaps'] == 'prime_half']
        self.assertEqual(len(family), 6)
        for avg in family:
            two = next(r for r in rows if r['gaps'] == '2' and r['side'] == avg['side']
                       and r['P'] == avg['P'])
            high = int(avg['max_gap'])//2
            low = max(int(avg['P']), high//2)
            self.assertEqual(int(avg['count']),
                             sum(len(factors(t)) == 1 for t in range(low+1, high+1)))
            for key in ('ordinary_model', 'full_model'):
                self.assertEqual(avg[key], two[key])

    def test_old_counts(self):
        rows = data('determinant')
        reference = data('two_block')
        shifted = data('two_block_shifts')
        self.assertEqual(len(shifted), 6)
        for ref in shifted:
            def match(row):
                return all(row[k] == ref[k] for k in ('P', 'side', 'pct'))
            group = {r['gaps']: r for r in rows if match(r)}
            old = [r for r in reference if match(r)]
            self.assertEqual(int(group['shift']['count']), int(ref['m']))
            self.assertAlmostEqual(float(group['shift']['shift_ordinary']),
                                   float(ref['distinct_primes']), delta=1e-9)
            self.assertAlmostEqual(float(group['shift']['shift_full']),
                                   sum(float(ref[k]) for k in
                                       ('distinct_primes', 'power_d_prime_q', 'power_q')), delta=1e-9)
            self.assertAlmostEqual(float(group['2']['ordinary']),
                                   sum(float(r['prime_score']) for r in old
                                       if r['small_block'] == 'prime'), delta=1e-9)
            self.assertAlmostEqual(float(group['2']['full']),
                                   sum(float(r['prime_score'])+float(r['power_score']) for r in old),
                                   delta=1e-9)
            self.assertAlmostEqual(float(group['2']['full_model']),
                                   sum(float(r['size_model']) for r in old), delta=1e-9)


if __name__ == '__main__':
    unittest.main()
