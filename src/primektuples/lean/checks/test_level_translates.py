"""Cross-checks for the ambiguity bounds, projections and regular trace averages."""
import csv
from itertools import product
from math import gcd
from pathlib import Path
import unittest

import numpy as np

from kloosterman_boxes import trace
from level_translates import (ambiguity, carrier, fibres, field_tables, profile,
                              project, weight)
from quartic_fibres import EXAMPLES, counts, critical


class LevelTranslatesTest(unittest.TestCase):
    def test_inverse_spectrum(self):
        for p, K, m, h in ((83, 3, 11*13, -2), (631, 5, 29*49, 2), (37, 4, 30, 7)):
            W = weight(p, K, m, h)
            j = np.array([s for s in range(1, K*K+1) if gcd(s, m) == 1])
            inv = np.array([pow(i, -1, p) for i in range(1, p)])
            spectrum = np.exp(2j*np.pi*((h*np.outer(inv, j)) % p)/p).sum(axis=1)
            spectrum /= K*np.sqrt(p)
            np.testing.assert_allclose(np.fft.fft(W)/p, np.r_[0, spectrum], atol=1e-12)

    def test_ambiguity_and_cube(self):
        p = 13
        w = weight(p, 3, 35)
        A = ambiguity(w)
        spec = np.fft.fft(w)/p
        r = np.arange(p)
        for b, xi in product(r, repeat=2):
            expected = (spec*spec[(r-xi) % p].conj()*np.exp(2j*np.pi*b*r/p)).sum()
            self.assertAlmostEqual(abs(A[b, xi]-expected), 0., places=11)
        # Compare with the direct eight-vertex product, not another FFT.
        x, y, z, t = np.indices((p, p, p, p))
        cube = np.ones_like(x, dtype=float)
        for i, j, k in product(range(2), repeat=3):
            cube *= w[(x+i*y+j*z+k*t) % p]
        self.assertAlmostEqual((abs(A)**4).sum()/p, cube.mean(), places=11)
        self.assertAlmostEqual((abs(A)**2).sum()/p, (w*w).mean()**2, places=11)
        self.assertAlmostEqual((abs(A[:, 0])**2).mean(), (abs(spec)**4).sum(), places=11)

    def test_chirp_and_block_split(self):
        p, K, m = 83, 3, 143
        w = weight(p, K, m)
        v = (trace(p)+1j*np.roll(w, 2))*carrier(p, 3, 5)
        for a, b in ((0, 0), (0, 11), (13, 61)):
            phi = carrier(p, a, b)
            shifted = ambiguity(w*phi.conj())[:, 0]
            A = ambiguity(w)
            r = np.arange(p)
            np.testing.assert_allclose(shifted, A[r, 2*a*r % p]*phi.conj(), atol=2e-12)
            args = ([9, 14, 28, 17, 15], -5, 13, a, b)
            pw, pv = project(w, *args), project(v, *args)
            np.testing.assert_allclose(project(pv, *args), pv, atol=1e-12)
            self.assertAlmostEqual(abs(np.vdot(v, w)-np.vdot(pv, pw)-
                                       np.vdot(v-pv, w-pw)), 0., places=11)
            rho = np.max(abs(shifted[1:]))
            H = 9
            seq = w*phi.conj()
            avg = sum(np.roll(seq, 5*i) for i in range(H))/H
            self.assertLessEqual(np.mean(abs(avg)**2), 1/H+rho+1e-12)
        with self.assertRaises(ValueError):
            project(w, [7, 9])

    def test_integer_lift(self):
        p, h, a, b, s = 83, 2, 1, 7, 3
        q = 5
        r = (q*h*pow(s, -1, p)) % p
        hits = 0
        for x, y in product(range(1, 28), repeat=2):
            if (h*a*pow(x, -1, p)-h*b*pow(y, -1, p)-s) % p:
                continue
            hits += 1
            lifted = q*x*y-r*(a*y-b*x)
            self.assertEqual(lifted % p, 0)
            self.assertEqual((q*x-r*a)*(q*y+r*b), q*lifted-r*r*a*b)
            self.assertNotEqual((q*lifted-r*r*a*b) % p, 0)
        self.assertGreater(hits, 0)

    def test_fast_counts(self):
        for p, c in EXAMPLES:
            f = trace(p)
            _, P, extra = fibres(p, np.array([c]), f, field_tables(p))
            np.testing.assert_array_equal(P[0], counts(p, c)[1])
            np.testing.assert_array_equal(extra[0], critical(p, c))

    def test_archive(self):
        folder = Path(__file__).parent
        with (folder/"level_translates.csv").open(newline="") as src:
            saved = list(csv.reader(src))[1:]
        with (folder/"gap_averages.csv").open(newline="") as src:
            previous = {int(row["K"]): float(row["signed_plus2"]) for row in csv.DictReader(src)}
        self.assertEqual([int(row[0]) for row in saved], [3, 4, 5, 6])
        for row in saved:
            K = int(row[0])
            actual = np.array(profile(K), dtype=float)
            np.testing.assert_allclose(actual, np.array(row, dtype=float), atol=1e-10, rtol=0)
            self.assertAlmostEqual(actual[3], previous[K], places=11)
            self.assertAlmostEqual(actual[4], actual[5]+actual[6], places=11)


if __name__ == "__main__":
    unittest.main()
