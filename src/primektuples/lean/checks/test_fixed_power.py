"""Direct checks of the finite projection in FIXED_POWER.md."""
from importlib.util import find_spec
from math import gcd, prod
import unittest

import numpy as np

from test_prime_steps import read, ramanujan


@unittest.skipUnless(find_spec('numba'), 'Numba required for the prime-step counter')
class FixedPowerTests(unittest.TestCase):
    def test_components(self):
        from fixed_power import parameters, components
        for z, j, y in ((3, 1, 5), (5, 1, 7), (5, 2, 5), (7, 1, 11)):
            k, primes, sizes, coeff = parameters(z, j, y)
            # Use n = 47 + 6t, p = 47, h = 2 and remove both roots locally.
            t = np.arange(6000)
            n = 47+6*t
            ok = np.ones(len(t), dtype=bool)
            for r in primes[2:]:
                ok &= (n % r != 0) & ((47*n+2) % r != 0)
            pos = np.flatnonzero(ok & (t % 17 < 4))
            W = 0.9*len(pos)
            E = components(pos, W, k, primes, sizes)
            self.assertGreaterEqual(min(E), -1e-8)
            for mask, a in enumerate(sizes):
                d = prod(int(r) for i, r in enumerate(primes) if mask & (1 << i))
                counts = np.unique(pos % (k*d), return_counts=True)[1]
                sq = ((counts-W/a)**2).sum()+(a-len(counts))*(W/a)**2
                self.assertAlmostEqual(a*sq/W, sum(E[i] for i in range(len(E))
                                                  if (i & mask) == i))
            R = prod(map(int, primes))
            pairs = sum(gcd(int(x-y), k*R) == k for x in pos for y in pos)
            factor = sizes[0]*prod((r if r <= z else r-2)/(r-1 if r <= z else r-3)
                                   for r in primes)
            signed = coeff@E
            self.assertAlmostEqual(signed, factor*pairs/W-2*len(pos)+W)
            self.assertLessEqual(abs(signed-E[0]+E[1]), sum(E[2:])/2 + 1e-8)
            self.assertAlmostEqual(coeff[1], -1.)
            self.assertLessEqual(np.abs(coeff[2:]).max(), 0.5)
            if z >= 5:
                self.assertLessEqual(np.abs(coeff[4:]).max(), 0.25)

    def test_fourier_projection(self):
        from fixed_power import parameters, components
        k, primes, sizes, coeff = parameters(3, 1, 5)
        R = prod(map(int, primes))
        D = k*R
        pos = np.array([3, 4, 5, 8, 13, 14, 18, 19, 20, 45, 50, 84, 99, 183, 1970])
        self.assertTrue(all(x % 5 in (0, 3, 4) for x in pos))
        W = 14.
        energy = components(pos, W, k, primes, sizes)
        fft = np.fft.fft(np.bincount(pos % D, minlength=D))
        total = 0.
        for q in range(1, D+1):
            if D % q == 0:
                value = sum(abs(fft[a*(D//q)])**2 for a in range(q) if gcd(a, q) == 1)
                total += value*ramanujan(q, k)/ramanujan(q, 0)
        self.assertAlmostEqual(total/((1-2/(4*3))*W)-2*len(pos)+W, coeff@energy)

    def test_diagonal_cancellation(self):
        from fixed_power import parameters, components
        for z in (3, 5, 7):
            k, primes, sizes, coeff = parameters(z, 2, 13)
            for pos in (np.array([], dtype=int), np.array([17])):
                E = components(pos, 1., k, primes, sizes)
                self.assertAlmostEqual(coeff@E, 1-2*len(pos))
                if len(pos):
                    for mask in range(1, len(E)):
                        self.assertAlmostEqual(abs(coeff[mask]*E[mask]), sizes[0])

    def test_binary_obstruction(self):
        for depth in range(1, 7):
            M = 2**(depth+1)
            g = np.ones(M)
            g[0] += 0.75
            self.assertGreater((g.mean()-1)**2, 0.)
            for j in range(1, depth+1):
                for odd in (1, 3, 7):
                    self.assertEqual((g-1) @ np.roll(g-1, 30**j*odd), 0.)

    def test_corrected(self):
        from fixed_power import parameters
        for z, j in ((5, 1), (7, 1), (5, 2)):
            k, primes, _, coeff = parameters(z, j, 13)
            for mask in range(1, len(coeff)):
                r = primes[mask.bit_length()-1]
                upper = 1/(r-1 if r <= z else r-3)
                corrected = coeff[mask]+upper
                if mask.bit_count() == 1:
                    self.assertAlmostEqual(corrected, 0.)
                else:
                    self.assertGreaterEqual(corrected+1e-12, upper/2)
                    self.assertLessEqual(corrected, 2*upper+1e-12)
        # Reconstruct the variance increments without the individual masks.
        for r in read('fixed_power'):
            if r['z'] != '5' or r['y'] != '5':
                continue
            parent = float(r['parent'])
            d2 = float(r['loss2'])
            d3 = 2*(float(r['loss3'])+float(r['gain6']))
            d5 = float(r['refined'])-parent-d2-d3
            corrected = float(r['crt'])+d2+d3/2+d5/4
            self.assertGreaterEqual(corrected+1e-8, parent)
            self.assertAlmostEqual(corrected, float(r['corrected_crt']))
            if (r['P'], r['side'], r['j']) == ('100003', 'CP', '1'):
                self.assertAlmostEqual(corrected, 2.652781244525, places=8)

    def test_archive(self):
        anchor = {(r['P'], r['side']): r for r in read('prime_steps') if r['K'] == '1'}
        rows = read('fixed_power')
        self.assertEqual(len(rows), len(anchor)*15)
        self.assertEqual(len({(r['P'], r['side'], r['k'], r['y']) for r in rows}), len(rows))
        for r in rows:
            a = anchor[r['P'], r['side']]
            self.assertEqual((r['rows'], r['hits']), (a['rows'], a['hits']))
            self.assertAlmostEqual(float(r['weight']), float(a['weight']), places=6)
            self.assertAlmostEqual(float(r['variance']), float(a['variance']))
            self.assertGreaterEqual(float(r['parent'])+1e-8, float(r['variance']))
            self.assertGreaterEqual(float(r['corrected_crt'])+1e-8, float(r['parent']))
            self.assertGreaterEqual(float(r['correction'])+1e-8, float(r['loss2']))
            for x in ('crt', 'signed'):
                self.assertAlmostEqual(float(r['corrected_'+x]),
                                       float(r[x])+float(r['correction']))
            self.assertAlmostEqual(float(r['positive'])-float(r['negative']), float(r['crt']))
            for x, y, d in (('crt', 'main', 'crt_main_L1'), ('main', 'signed', 'centering_L1'),
                            ('crt', 'signed', 'crt_signed_L1')):
                self.assertLessEqual(abs(float(r[x])-float(r[y])), float(r[d])+1e-8)
            self.assertLessEqual(abs(float(r['signed'])), float(r['signed_L1'])+1e-8)
            self.assertLessEqual(abs(float(r['crt'])), float(r['crt_L1'])+1e-8)
