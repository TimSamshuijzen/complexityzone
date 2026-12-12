"""Cross-check unitary divisor pairing without using its recurrence."""
import csv
from importlib.util import find_spec
from math import gcd, isqrt, log
from pathlib import Path
import unittest

import numpy as np

from complement_benchmark import benchmark
from test_mixed import factors


def direct(b):
    value = 0.
    for d in range(1, isqrt(b)+1):
        if b % d == 0 and gcd(d, b//d) == 1:
            value += (-1)**len(set(factors(d)))*(1-2*log(d)/log(b))
    return value


class ComplementTests(unittest.TestCase):
    @unittest.skipUnless(find_spec('numba'), 'Numba required for the fast counter')
    def test_unitary_divisors(self):
        from complement import unitary_score
        work = np.empty(1 << 10, dtype=np.int64)
        for b in list(range(2, 3001))+[3*5*7*11*13*17, 3**6*5**3*7**2*11, 99991**2]:
            fs = factors(b)
            blocks = np.array([p**fs.count(p) for p in set(fs)], dtype=np.int64)
            score = unitary_score(b, blocks, len(blocks), work)
            self.assertAlmostEqual(score, direct(b), places=11)
            if len(blocks) > 1 and len(blocks) % 2:
                self.assertAlmostEqual(score, 0., places=11)

    def test_benchmark(self):
        self.assertAlmostEqual(benchmark(2), 2*log(2), places=12)
        self.assertAlmostEqual(sum(benchmark(k) for k in range(2, 25)), 1., places=12)
        for k in range(2, 20, 2):
            self.assertAlmostEqual(benchmark(k, 32), benchmark(k), places=12)

    def test_against_mixed(self):
        with Path(__file__).with_name('mixed.csv').open() as source:
            references = {(r['P'], r['side']): r for r in csv.DictReader(source) if r['pct'] == '99'}
        with Path(__file__).with_name('complement.csv').open() as source:
            rows = list(csv.DictReader(source))
        self.assertEqual(len(references), 10)
        for (P, side), ref in references.items():
            group = [r for r in rows if r['P'] == P and r['side'] == side]
            self.assertEqual(sum(int(r['trials']) for r in group), int(ref['trials']))
            self.assertEqual(sum(int(r['prime']) for r in group), int(ref['mixed']))
            for r in group:
                k = int(r['distinct'])
                self.assertLess(float(r['max_error']), 1e-12)
                if k > 1 and k % 2:
                    self.assertEqual(float(r['net']), 0.)
                if k == 2:
                    self.assertEqual(float(r['negative']), 0.)
                if k == 4:
                    self.assertEqual(float(r['positive']), 0.)


if __name__ == '__main__':
    unittest.main()
