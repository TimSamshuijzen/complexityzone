"""Cross-check the twin transfer with elementary divisors and literal pairs."""
import csv
from importlib.util import find_spec
from io import StringIO
from math import gcd, isqrt, log
from pathlib import Path
import unittest

import numpy as np

from test_mixed import factors


def literal(n):
    ps = factors(n)
    if len(set(ps)) != len(ps):
        return 0, 0.
    score = sum((-1)**len(factors(d))*(1-2*log(d)/log(n))
                for d in range(1, isqrt(n)+1) if n % d == 0)
    return len(ps), score


@unittest.skipUnless(find_spec('numba'), 'Numba required for the segmented count')
class EvenPairsTests(unittest.TestCase):
    def test_literal_pairs(self):
        from even_pairs import prefixes, summarize
        endpoints = [3, 5, 6, 9, 100, 1001, 20000]
        m, a = np.zeros((2, 11, 11))
        start = 3
        for x, actual, absolute in prefixes(endpoints, segment=43):
            for n in range(start, x+1, 2):
                k, u = literal(n)
                j, v = literal(n+2)
                m[k, j] += u*v
                a[k, j] += abs(u*v)
                start = n+2
            np.testing.assert_allclose(actual, m, atol=1e-10)
            np.testing.assert_allclose(absolute, a, atol=1e-10)
            pp, ph, hp, hh, ee, delta, *parts, total = summarize(actual, absolute)
            self.assertAlmostEqual(ee, pp+hh-ph-hp)
            self.assertAlmostEqual(sum(parts), ee)
            self.assertGreaterEqual(total+1e-10, abs(ee))

    def test_modular_hyperbola_change_of_variables(self):
        # The composite-modulus fourth moment counts two representations
        # of a sum with equal sums of inverses.
        from collections import Counter
        for q in (3, 9, 15, 25, 27, 35, 45, 81, 105):
            units = [u for u in range(q) if gcd(u, q) == 1]
            group = Counter(((u+v) % q, (pow(u, -1, q)+pow(v, -1, q)) % q)
                            for u in units for v in units)
            moment = sum(k*k for k in group.values())
            direct = 0
            for t in range(q):
                mod = q//gcd(q, t)
                for u in units:
                    if gcd(t-u, q) == 1:
                        for v in units:
                            if gcd(t-v, q) == 1 and (u-v)*(t-u-v) % mod == 0:
                                direct += 1
            self.assertEqual(direct, moment)
            self.assertLessEqual(moment, q*q*sum(q % d == 0 for d in range(1, q+1))**2)

    def test_archive(self):
        from even_pairs import output
        buf = StringIO()
        output(csv.writer(buf, lineterminator="\n"))
        saved = Path(__file__).with_name("even_pairs.csv").read_text()
        self.assertEqual(buf.getvalue(), saved)


if __name__ == "__main__":
    unittest.main()
