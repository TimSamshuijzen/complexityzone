"""Direct checks of the binary and ternary interactions."""
from importlib.util import find_spec
from math import gcd, log
from fractions import Fraction
import unittest

import numpy as np

from test_prime_steps import read


def z2(pos, d):
    return sum(int(x)**2 for x in np.bincount(pos % d))


@unittest.skipUnless(find_spec('numba'), 'Numba required for the prime-step counter')
class BinaryTernaryTests(unittest.TestCase):
    def test_cells(self):
        from binary_ternary import interactions
        for k in (1, 6, 30, 210, 900):
            for pos in (np.array([], dtype=int), np.array([3]),
                        np.flatnonzero(np.arange(311)**2 % 23 < 10)):
                s, t, u, v = [z2(pos, k*r) for r in (1, 2, 3, 6)]
                expected = [2*t-s, (3*u-s)/2, (6*v-3*u-2*t+s)/2]
                j = interactions(pos, k)
                np.testing.assert_array_equal(j, expected)
                freq = sum(abs(np.exp(2j*np.pi*((pos[pos%k == b]-b)//k)/6).sum())**2
                           for b in range(k))
                self.assertAlmostEqual(j[2], freq)
        # Equal row sums and equal column sums, with a nonzero interaction.
        pos = np.array([0, 6, 2, 1, 7, 5])
        np.testing.assert_array_equal(interactions(pos, 1), [0, 0, 12])

    def test_primitive_characters(self):
        from binary_ternary import interactions
        # k=30. The highest digits require full conductors 8 and 27.
        # All four characters at 5 are available. Test both n and pn+h.
        k = 30
        for p in (47, 53):
            for h in (2, -2):
                start = 1 if p % 3 == h % 3 else 5
                t = np.arange(600)
                n = start+6*t
                pos = t[(n*(p*n+h) % 5 != 0) & ((t**3+1) % 31 < 11)]
                n = start+6*pos
                for numbers in (n, p*n+h):
                    i8 = [(-1)**s*5**r % 8 for s in range(2) for r in range(2)]
                    i27 = [pow(2, r, 27) for r in range(18)]
                    i5 = [pow(2, r, 5) for r in range(4)]
                    a = np.array([i8.index(x % 8) for x in numbers])
                    b = np.array([i27.index(x % 27) for x in numbers])
                    c = np.array([i5.index(x % 5) for x in numbers])
                    energy = 0.
                    twists = {}
                    for s in range(2):
                        for r in range(18):
                            if r % 3:
                                for j in range(4):
                                    phase = (s*(a//2)+a%2)/2 + r*b/18 + j*c/4
                                    twists[s, r, j] = np.exp(2j*np.pi*phase).sum()
                                    energy += abs(twists[s, r, j])**2
                    self.assertAlmostEqual(energy, 2*48*interactions(pos, k)[2], places=7)
                    # On the three allowed units mod 5 every missing Fourier
                    # coefficient follows from the other three. Also use the
                    # sign mod 3 and complex conjugation.
                    missing = (-h*pow(p, -1, 5) if numbers is n else h) % 5
                    e18 = rebuilt = 0.
                    for s in range(2):
                        for r in (1, 2, 4):
                            pred = 0j
                            for j in (1, 2, 3):
                                e18 += abs(twists[s, r, j])**2
                                pred -= np.exp(-2j*np.pi*j*i5.index(missing)/4)*twists[s, r, j]
                            self.assertAlmostEqual(abs(pred-twists[s, r, 0]), 0., places=8)
                            rebuilt += abs(pred)**2
                    self.assertAlmostEqual(energy, 4*(e18+rebuilt), places=7)
                    self.assertLessEqual(4*e18, energy+1e-8)
                    self.assertLessEqual(energy, 16*e18+1e-8)

    def test_grid(self):
        from binary_ternary import interactions, allowed
        pos = np.flatnonzero(np.arange(503)**2 % 19 <= 11)
        k = 30
        def value(m, n):
            d = k*2**m*3**n
            return allowed(d)*z2(pos, d)
        for m, n in ((0, 2), (3, 4), (5, 2)):
            total = 0
            for i in range(m):
                for j in range(n):
                    d = k*2**i*3**j
                    total += 2*allowed(d)*interactions(pos, d)[2]
            self.assertEqual(total, value(m, n)-value(0, n)-value(m, 0)+value(0, 0))

    def test_lags(self):
        from binary_ternary import interactions, project
        from prime_steps import lags
        hits = (np.arange(603)**3 % 17 < 9).astype(float)
        for k in (1, 6, 30, 210, 900):
            j = interactions(np.flatnonzero(hits), k)
            np.testing.assert_allclose(j-hits.sum(), project(2*lags(hits)[k::k]), atol=1e-8)
            gaps = np.arange(1, 101)
            weights = np.cos(gaps)
            def c(d, g):
                return sum(np.cos(2*np.pi*a*g/d) for a in range(d) if gcd(a, d) == 1)
            for i, d in enumerate((2, 3, 6)):
                v = sum(w*c(d, g) for g, w in zip(gaps, weights))/(1 if d == 2 else 2)
                self.assertAlmostEqual(project(weights)[i], v)

    def test_quadratic_contrast(self):
        from binary_ternary import contrast
        b, c = log(2), log(3)
        for x in (0., 4., 13.):
            for A, B, C in ((0., 1., 7.), (-0.5, 3., 1.), (1., 2., -3.)):
                s, t, u, v = (A*y*y+B*y+C for y in (x, x-b, x-c, x-b-c))
                j = [2*t-s, (3*u-s)/2, (6*v-3*u-2*t+s)/2]
                self.assertAlmostEqual(contrast(j)[2], -A*log(9/8))
        # The missing zero separation identity, exactly on triangular kernels.
        for H in range(1, 42):
            for a in range(1, H+1):
                f = Fraction(H % a, a)
                left = 2*sum(1-Fraction(d, H) for d in range(a, H+1, a))
                right = Fraction(H, a)-1+Fraction(a, H)*f*(1-f)
                self.assertEqual(left, right)

    def test_archive(self):
        from binary_ternary import contrast, triangles
        from shared_prime import constants
        old = {(r['P'], r['side'], r['k']): r for r in read('fixed_power')}
        diag = {(r['P'], r['side']): float(r['diagonal']) for r in read('shared_prime')}
        rows = read('binary_ternary')
        self.assertEqual(len(rows), len(old))
        for r in rows:
            key = r['P'], r['side'], r['k']
            prev = old[key]
            self.assertEqual((r['hits'], r['rows']), (prev['hits'], prev['rows']))
            self.assertAlmostEqual(float(r['diagonal']), diag[key[:2]])
            for d, col in [('2', 'loss2'), ('3', 'loss3'), ('6', 'gain6')]:
                self.assertAlmostEqual(float(r['j'+d]), float(r['diagonal'])+float(r['off'+d]))
                scale = float(r['allowed'])*float(r['rows'])/float(r['weight'])
                self.assertAlmostEqual(float(r['j'+d])*scale, float(prev[col]), places=6)
            self.assertAlmostEqual(float(r['I6_mass']), 2*float(prev['gain6']))
            self.assertAlmostEqual(float(r['residual6']), float(r['off6'])-float(r['model6']))
            for tag in ('off', 'model', 'unit'):
                c = contrast([float(r[tag+d]) for d in ('2', '3', '6')])
                self.assertAlmostEqual(c[2], float(r[tag+'_contrast']))
        data = read('binary_ternary_triangles')
        self.assertEqual(len(data), 18)
        products = constants()
        for k in (6, 30, 210):
            obs = [r for r in data if r['k'] == str(k)]
            for a, b in zip(obs, triangles(k, products, (2, 3))):
                self.assertAlmostEqual(float(a['scaled_contrast']), float(b[6]))
            self.assertLess(abs(float(obs[-1]['error'])), .003)
