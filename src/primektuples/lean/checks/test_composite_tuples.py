"""Direct divisor checks for the all-pattern comparison."""
import csv
from io import StringIO
from math import log, prod
from pathlib import Path
import unittest

import numpy as np

from composite_tuples import PARAMETERS, PATTERNS, cutoff, experiment, output
from test_mixed import factors


def literal(x, h, s):
    k = len(h)
    _, a, c = PARAMETERS[k]
    row = np.zeros(6+k-1)
    data = {}
    for m in range(x+1, 2*x+1+max(h)):
        primes = factors(m)
        ds = [(1, 1)]
        for p in set(primes):
            ds += [(d*p, -sign) for d, sign in ds]
        value = sum(sign*cutoff(log(d)/log(x), a, c) for d, sign in ds)
        data[m] = len(primes) == 1, min(primes), value
    for n in range(x+1, 2*x+1):
        ps, mins, weights = zip(*(data[n+i] for i in h))
        if s and min(mins)**s <= x:
            continue
        t = k-sum(ps)
        term = (t-1)*prod(w for w, p in zip(weights, ps) if not p) if t >= 2 else 0
        singles = sum(prod(w for j, w in enumerate(weights) if i != j)
                      for i, p in enumerate(ps) if p)
        row[:6] += [1, t == 0, prod(weights), singles, term, abs(term)]
        if t >= 2:
            row[t+4] += term
    return row


class CompositeTests(unittest.TestCase):
    def test_patterns_and_endpoint(self):
        for h in PATTERNS+((1, 3, 7), (0, 1)):
            for x in (101, 1000):
                depths = (0, 2, 4)
                table = experiment(x, h, depths, block=57)
                for s, row in zip(depths, table):
                    np.testing.assert_allclose(row, literal(x, h, s), atol=1e-8)
                    self.assertAlmostEqual(row[4], row[1]+(len(h)-1)*row[2]-row[3])
                    self.assertAlmostEqual(row[4], row[6:].sum())
                    self.assertEqual(row[1], table[0, 1])

    def test_flat_zone_and_levels(self):
        for k, (b, a, c) in PARAMETERS.items():
            self.assertTrue(0 < b/(k-1) < a < c)
            self.assertLess(k*c+b, 1)
            if k != 2:
                self.assertLess((k-1)*c+b, .5)
            self.assertEqual(cutoff(a, a, c), 1)
            self.assertEqual(cutoff(c, a, c), 0)
            for i in range(1, 100):
                t = a+(c-a)*i/100
                self.assertAlmostEqual(cutoff(t, a, c)+cutoff(a+c-t, a, c), 1.)

    def test_mobius_crossing(self):
        # If truncating the inclusion-exclusion changes it, there is a
        # product of the selected primes in (R, R*Y].
        for n in range(20, 500):
            for h in PATTERNS:
                primes = {p for i in h for p in factors(n+i) if p <= 13}
                ds = [(1, 1)]
                for p in primes:
                    ds += [(p*d, -sign) for d, sign in ds]
                for r in (1, 17, 100):
                    actual = int(not primes)
                    partial = sum(sign for d, sign in ds if d <= r)
                    if partial != actual:
                        self.assertTrue(any(r < d <= 13*r for d, _ in ds))

    def test_archive(self):
        buf = StringIO()
        output(csv.writer(buf, lineterminator="\n"))
        saved = Path(__file__).with_name("composite_tuples.csv").read_text()
        self.assertEqual(buf.getvalue(), saved)


if __name__ == "__main__":
    unittest.main()
