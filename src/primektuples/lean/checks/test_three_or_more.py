"""Check both sides of the short-interval comparison at finite endpoints."""
import csv
from importlib.util import find_spec
from io import StringIO
from math import isqrt, log
from pathlib import Path
import unittest

import numpy as np

from test_mixed import factors


def literal(n, delta):
    ps = factors(n)
    if len(set(ps)) != len(ps):
        return 0, 0.
    ans = sum((-1)**len(factors(d))*min(1., (0.5-log(d)/log(n))/delta)
              for d in range(1, isqrt(n)+1) if n % d == 0)
    return len(ps), ans


@unittest.skipUnless(find_spec('numba'), 'Numba required for the segmented count')
class ThreeOrMoreTests(unittest.TestCase):
    def test_strip_and_transfer(self):
        from three_or_more import experiment, summarize
        x, widths = 30001, [.04, .01, .001]
        mass, absolute = experiment(x, widths, segment=47)
        for delta, m, a in zip(widths, mass, absolute):
            expected = np.zeros_like(m)
            expected_abs = np.zeros_like(m)
            k, t = literal(3, delta)
            for n in range(3, x+1, 2):
                j, v = literal(n+2, delta)
                expected[k, j] += t*v
                expected_abs[k, j] += abs(t*v)
                if k >= 2:
                    largest = log(max(factors(n)))/log(n)
                    if largest > .5+delta:
                        self.assertAlmostEqual(t, 0.)
                    if k == 3 and largest <= .5-delta:
                        self.assertAlmostEqual(t, -2.)
                    if k == 2:
                        self.assertAlmostEqual(t, max(0., 1-(largest-.5)/delta))
                k, t = j, v
            np.testing.assert_allclose(m, expected, atol=1e-9)
            np.testing.assert_allclose(a, expected_abs, atol=1e-9)
            pp, pt, tp, tt, bb, b33, total, strip = summarize(m, a)
            self.assertAlmostEqual(pp+tt-pt-tp, bb, places=8)
            self.assertGreaterEqual(total+1e-9, b33)
            self.assertGreaterEqual(strip+1e-9, abs(tt-m.sum()))

    def test_archive(self):
        from three_or_more import output
        buf = StringIO()
        output(csv.writer(buf, lineterminator="\n"))
        saved = Path(__file__).with_name("three_or_more.csv").read_text()
        self.assertEqual(buf.getvalue(), saved)


if __name__ == "__main__":
    unittest.main()
