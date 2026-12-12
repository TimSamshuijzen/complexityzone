"""Independent factorization, line and Fourier checks for SHORT_LINES.md."""
from importlib.util import find_spec
from math import gcd, log
import unittest

import numpy as np

from test_mixed import factors
from test_prime_steps import read
from test_single_twist import divisors, mangoldt
from survival import primes_through


def direct(t, C):
    out = {}
    if C == 0:
        out[1] = -1.
    for d in divisors(t):
        if d <= max(C, 1):
            continue
        c = 0.
        for a in divisors(d):
            f = factors(a)
            if a <= max(C, 1) and len(f) == len(set(f)):
                c += (-1)**len(f)*mangoldt(d//a)
        if d == t:
            c -= mangoldt(t)
        out[d] = c/log(t)
    return out


@unittest.skipUnless(find_spec('numba'), 'Numba required for the prime counter')
class ShortLineTests(unittest.TestCase):
    def test_packets(self):
        from short_lines import packet
        primes = np.array(primes_through(200))
        for t in [*range(21, 401), 7**5, 11**4, 7*11*13*17]:
            for C in (0, 1, 7, 17):
                expected = direct(t, C)
                d, a, prime = packet(t, C, primes)
                self.assertEqual(sorted(d), sorted(divisors(t)))
                self.assertEqual(prime, len(factors(t)) == 1)
                np.testing.assert_allclose(a, [expected.get(r, 0.) for r in d], atol=1e-13)

    def test_distinguished_prime(self):
        from short_lines import packet
        primes = np.array(primes_through(300))
        for t in (7*11*101, 7*13*19*23, 7**3*13, 11*29*31, 7*11**3*13, 7*11*101*103):
            for C in (0, 7, 11, 17):
                d, a, _ = packet(t, C, primes)
                for r, w in zip(d, a):
                    if r <= max(1, C)**2 or r == t:
                        continue
                    # Higher powers of a prime in the quotient are omitted in (17).
                    q = [v for v in divisors(r) if r//v <= max(C, 1) and mangoldt(v)]
                    if any(len(factors(v)) != 1 for v in q):
                        continue
                    self.assertLessEqual(len(q), 1)
                    expected = 0.
                    if q:
                        f = factors(r//q[0])
                        if len(f) == len(set(f)):
                            expected = (-1)**len(f)*log(q[0])/log(t)
                    self.assertAlmostEqual(w, expected)

    def test_regions(self):
        from short_lines import row, thresholds
        from single_twist import character
        primes = np.array(primes_through(500))
        chi = character(0, 2, 2)
        P = 317
        X = P*P
        for p, last, U, Y in ((47, 1267, 7, 19), (211, 439, 0, 17)):
            for h in (2, -2):
                count, twist, sums, mass = row(p, last, h, U, Y, X, *thresholds(P),
                                               primes, chi)
                expected = np.zeros(4, dtype=complex)
                total = np.zeros(4)
                prime = []
                for n in range(p, last+1):
                    b = p*n+h
                    if gcd(n*b, 1080) != 1:
                        continue
                    if len(factors(n)) == len(factors(b)) == 1:
                        prime.append(n)
                    a, c = direct(n, U), direct(b, Y)
                    for ell, left in a.items():
                        for r, right in c.items():
                            step = p*ell*r
                            if step <= X:
                                j = 0
                            elif step**50 <= X**51:
                                j = 1
                            elif r**100 <= X**49 and step**100 <= X**99*min(p, r)**50:
                                j = 2
                            else:
                                j = 3
                            expected[j] += chi[n % 1080]*left*right
                            total[j] += abs(left*right)
                self.assertEqual(count, len(prime))
                self.assertAlmostEqual(abs(twist-sum(chi[n % 1080] for n in prime)), 0.)
                np.testing.assert_allclose(sums, expected, atol=1e-11)
                np.testing.assert_allclose(mass, total, atol=1e-11)

    def test_poisson(self):
        from single_twist import character, MOD
        chi = character(0, 2, 2)
        a = np.arange(MOD)
        # Compare actual Gaussian sums on a progression to their Fourier series.
        for p, ell, r in ((47, 1, 77), (53, 49, 121), (67, 13, 41)):
            m = p*ell
            for h in (-2, 2):
                f = chi[(ell*a) % MOD]*(np.gcd(m*a+h, MOD) == 1)
                t = -h*pow(m, -1, r) % r
                width = 270*r
                center = width*.73
                s = t+r*np.arange(-2200, 2601)
                left = f[s % MOD]@np.exp(-np.pi*((s-center)/width)**2)
                right = 0.j
                freq = np.fft.ifft(f)
                for k in range(MOD):
                    if k % 2 == 0 or (h*k+2*m*r) % 3:
                        self.assertLess(abs(freq[k*pow(r, -1, MOD) % MOD]), 1e-12)
                for k in range(-24, 25):
                    c = freq[k*pow(r, -1, MOD) % MOD]
                    j = -h*k*pow(MOD*m, -1, r) % r
                    y = k/(MOD*r)
                    right += c*np.exp(2j*np.pi*(j/r-center*y)-np.pi*(width*y)**2)
                self.assertLess(abs(left-right*width/r), 1e-10)

    def test_archive(self):
        old = {(d['P'], d['side']): d for d in read('single_twist') if d['sample'] == 'all'}
        rows = read('short_lines')
        self.assertEqual(len(rows), 8)
        for d in rows:
            ref = old[d['P'], d['side']]
            self.assertEqual((d['rows'], d['hits']), (ref['rows'], ref['hits']))
            self.assertAlmostEqual(float(d['abs_twist'])/float(ref['weight']),
                                   float(ref['abs_twist']), places=9)
            for k in ('long', 'cross', 'extra', 'tail'):
                self.assertLessEqual(float(d['abs_'+k]), float(d['mass_'+k])+1e-9)
            self.assertLessEqual(abs(float(d['tail_error'])-float(d['transfer_error'])),
                                 float(d['abs_removed'])+1e-9)
