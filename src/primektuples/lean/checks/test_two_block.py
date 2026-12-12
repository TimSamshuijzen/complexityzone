"""Independent checks for the two-block model and cofactor test."""
from bisect import bisect_right
import csv
from importlib.util import find_spec
from math import gcd, isqrt, log
from pathlib import Path
import unittest

import numpy as np

from survival import primes_through
from test_mixed import factors


class TwoBlockTests(unittest.TestCase):
    @unittest.skipUnless(find_spec('numba'), 'Numba required for the fast counter')
    def test_strict_cutoff_and_moments(self):
        from two_block import EDGES, TERMS, blocks_through, estimate, moments
        P = 101
        pairs = blocks_through(P)
        direct = []
        for d in range(3, P+1, 2):
            f = factors(d)
            if len(set(f)) == 1:
                direct.append((d, f[0]))
        self.assertEqual(pairs, direct)
        # Repeated inputs and exact squares exercise the cumulative sum.
        values = [b for d, _ in direct for b in (d*d-2, d*d, d*d+2)] + [81, 81, 27]
        hist = moments(np.array(values, dtype=np.int64),
                       np.array([d*d for d, _ in pairs], dtype=np.int64), log(P), TERMS)
        expected = np.zeros((2, len(EDGES)))
        for b in values:
            for d, p in direct:
                if d*d < b:
                    expected[int(p != d), bisect_right(EDGES, d)-1] += (
                        2*log(d)*(p-1)/((p-2)*d*log(b)*log(b/d)))
        np.testing.assert_allclose(estimate(P, pairs, hist), expected, rtol=4e-13, atol=1e-14)

    @unittest.skipUnless(find_spec('numba'), 'Numba required for the fast counter')
    def test_direct_divisors(self):
        from two_block import EDGES, classify
        values = list(range(3, 5000, 2))+[3**5*5**4, 101*103*107, 10007*10009]
        expected = np.zeros((2, len(EDGES), 6))
        for b in values:
            for d in range(3, isqrt(b-1)+1, 2):
                q, rem = divmod(b, d)
                if rem or gcd(d, q) != 1:
                    continue
                f = factors(d)
                if len(set(f)) != 1:
                    continue
                p = f[0]
                w = 2*log(d)/log(b)
                row = expected[int(p != d), bisect_right(EDGES, d)-1]
                row[0] += 1
                row[1] += w*1.32*(p-1)/((p-2)*log(q))
                cofactor = factors(q)
                if len(set(cofactor)) == 1:
                    i = 2 if len(cofactor) == 1 else 4
                    row[i] += 1
                    row[i+1] += w
        got = classify(np.array(values, dtype=np.int64),
                       np.array(primes_through(isqrt(max(values))), dtype=np.int64),
                       1.32, np.array(EDGES, dtype=np.int64))
        np.testing.assert_allclose(got, expected, rtol=1e-12)

    @unittest.skipUnless(find_spec('numba'), 'Numba required for the fast counter')
    def test_shifted_products(self):
        from two_block_shifts import larger_blocks, shifted_scores, shifts
        from cancellation import trial_blocks
        for P in (19, 47, 101):
            W, m, singular = shifts(P)
            self.assertLessEqual((W*m)**5, P**6)
            self.assertGreater((W*(m+1))**5, P**6)
            self.assertEqual((W, singular), (2, 2.) if P == 19 else (6, 1.5))
            blocks = larger_blocks((P*P-1+m*W)//3)
            for side in (0, 1):
                trials = np.concatenate([v for v, _ in trial_blocks(P, side, exponents=(99,))])
                expected = np.zeros((2, 2))
                for b in trials:
                    for k in range(1, m+1):
                        n = int(b)+(1-2*side)*k*W
                        if n <= 1:
                            continue
                        f = factors(n)
                        if len(set(f)) == 2:
                            (d, p), (q, r) = sorted((p**f.count(p), p) for p in set(f))
                            expected[int(d != p), int(q != r)] += 2*log(d)/log(n)
                np.testing.assert_allclose(
                    shifted_scores(P, trials, side, W, m, blocks), expected, rtol=1e-12)

    @unittest.skipUnless(find_spec('numba'), 'Numba required for the fast counter')
    def test_log_intervals(self):
        from two_block import band_cuts, classify
        P = 317
        cuts = band_cuts(P)
        for d in range(1, P+1):
            for cut, (a, b) in zip(cuts[d-1], [(1, 16), (1, 4), (2, 5)]):
                n = int(cut)
                self.assertLess((n-1)**a, d**b)
                if n < P*P:
                    self.assertGreaterEqual(n**a, d**b)
        values = np.arange(3, 5000, 2, dtype=np.int64)
        actual = classify(values, np.array(primes_through(P), dtype=np.int64),
                          1.32, np.arange(4), cuts)
        counts = np.zeros((2, 4))
        for n in values:
            f = factors(int(n))
            for p in set(f):
                d = p**f.count(p)
                if d*d < n:
                    j = sum(d**b > int(n)**a for a, b in [(1, 16), (1, 4), (2, 5)])
                    counts[int(d != p), j] += 1
        np.testing.assert_array_equal(actual[:, :, 0], counts)

    def test_interval_totals(self):
        with Path(__file__).with_name('two_block_intervals.csv').open() as source:
            intervals = list(csv.DictReader(source))
        with Path(__file__).with_name('two_block.csv').open() as source:
            ranges = [r for r in csv.DictReader(source) if r['small_block'] == 'prime']
        self.assertEqual(len(intervals), 40)
        for key in {(r['P'], r['side']) for r in ranges}:
            expected = [r for r in ranges if (r['P'], r['side']) == key]
            got = [r for r in intervals if (r['P'], r['side']) == key]
            self.assertEqual(len(got), 4)
            self.assertEqual(sum(int(r['hits']) for r in expected),
                             sum(int(r['prime_hits']) for r in got))
            for field in ('prime_q', 'power_q', 'local', 'prime_score', 'power_score'):
                self.assertAlmostEqual(sum(float(r[field]) for r in expected),
                                       sum(float(r[field]) for r in got), delta=6e-10)

    def test_against_complement(self):
        with Path(__file__).with_name('complement.csv').open() as source:
            references = [r for r in csv.DictReader(source) if r['distinct'] == '2']
        with Path(__file__).with_name('two_block.csv').open() as source:
            rows = list(csv.DictReader(source))
        self.assertEqual(len(references), 10)
        for ref in references:
            group = [r for r in rows if all(r[k] == ref[k] for k in ('P', 'side', 'pct'))]
            count = sum(int(r['prime_q']) + int(r['power_q']) for r in group)
            ordinary = sum(int(r['prime_q']) for r in group if r['small_block'] == 'prime')
            score = sum(float(r['prime_score']) + float(r['power_score']) for r in group)
            self.assertEqual(count, int(ref['trials']))
            self.assertEqual(count-ordinary, int(ref['repeated']))
            self.assertAlmostEqual(score, float(ref['net'])/float(ref['target']), delta=1.2e-9)


if __name__ == '__main__':
    unittest.main()
