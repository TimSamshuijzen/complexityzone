"""Hybrid coefficients, two conventions for absolute values and direct sums."""
from importlib.util import find_spec
from math import log, pi
from pathlib import Path
import csv
from io import StringIO
import unittest

import numpy as np

from test_even_pairs import literal as complementary
from test_three_or_more import literal as ramp


@unittest.skipUnless(find_spec('numba'), 'Numba required for the segmented count')
class HybridTests(unittest.TestCase):
    def test_literal(self):
        from hybrid_signs import experiment
        x, width = 30001, .01
        m = experiment(x, width, segment=31)
        direct = np.zeros_like(m)
        for n in range(3, x+1, 2):
            r, t = ramp(n, width)
            s, h = complementary(n+2)
            if r >= 3:
                direct[r] += [-t*h, abs(t)*h, abs(t*h), -t*(s == 1)]
        np.testing.assert_allclose(m, direct, atol=1e-9)

    def test_sine_sum_and_kernels(self):
        from hybrid_signs import coefficient
        self.assertAlmostEqual(sum(coefficient(r) for r in range(3, 32)), 1., places=13)
        self.assertAlmostEqual(coefficient(3), pi**2/6)
        for a in (1., 3., 25., 130.):
            for t in (.1, 1., 3., 10., 25., 100.):
                h = 1e-5
                def kernel(lam):
                    return log((lam**2+(t+a)**2)/(lam**2+(t-a)**2))/4
                slope = (kernel(1-h)-kernel(1+h))/(2*h)
                expected = .5/(1+(t-a)**2)-.5/(1+(t+a)**2)
                self.assertGreaterEqual(kernel(1), 0.)
                self.assertAlmostEqual(slope, expected, places=9)

    def test_archive(self):
        from hybrid_signs import output
        buf = StringIO()
        output(csv.writer(buf, lineterminator="\n"))
        saved = Path(__file__).with_name("hybrid_signs.csv").read_text()
        self.assertEqual(buf.getvalue(), saved)


if __name__ == "__main__":
    unittest.main()
