"""Direct checks of the conductor-1080 calculations."""
from importlib.util import find_spec
from math import gcd, isqrt, log
import unittest

import numpy as np

from test_mixed import factors
from test_prime_steps import read
from survival import primes_through


def divisors(n):
    v = [d for d in range(1, isqrt(n)+1) if n % d == 0]
    return v + [n//d for d in v if d*d < n]


def small(n, Y):
    s = 0
    for d in divisors(n):
        if d <= Y:
            f = factors(d)
            if len(set(f)) == len(f):
                s += (-1)**len(f)
    return s


def mangoldt(n):
    f = factors(n)
    return log(f[0]) if len(set(f)) == 1 else 0.


@unittest.skipUnless(find_spec('numba'), 'Numba required for the prime counter')
class SingleTwistTests(unittest.TestCase):
    def test_transport(self):
        from single_twist import character, MOD, transfer
        chi = character(0, 2, 2)
        x = np.arange(MOD)
        for h in (2, -2):
            psi, gamma = transfer(h)
            valid = np.gcd(x*(x+h), MOD) == 1
            self.assertEqual(int(valid.sum()), 108)
            np.testing.assert_allclose(np.abs(gamma)**2, np.full(6, 1/6))
            np.testing.assert_allclose(chi[valid], gamma@psi[:, (x[valid]+h) % MOD],
                                       atol=1e-12)
            self.assertEqual(np.linalg.matrix_rank(psi[:, (x[valid]+h) % MOD]), 6)
            for c in [chi, *psi]:
                np.testing.assert_allclose(c, -np.roll(c, MOD//2), atol=1e-12)
                for q in (2, 3, 5):
                    # Some two units congruent modulo MOD/q have different values.
                    y = (x+MOD//q) % MOD
                    keep = np.gcd(x*y, MOD) == 1
                    self.assertGreater(max(abs(c[x[keep]]-c[y[keep]])), 0.1)
                for a in (2, 7, 37, 47, 53):
                    np.testing.assert_allclose(c[a*x % MOD], c[a]*c[x], atol=1e-12)
            self.assertAlmostEqual(abs(chi[valid].sum()), 0.)

    def test_rows(self):
        from single_twist import character, mobius, sieve_row, transfer
        primes = np.array(primes_through(2000), dtype=np.int64)
        prime = np.zeros(2001, dtype=np.bool_)
        prime[primes] = True
        chi = character(0, 2, 2)
        for h in (2, -2):
            psi, _ = transfer(h)
            for p, last, U, Y in ((47, 127, 2, 11), (353, 1900, 7, 41)):
                hits, plus, minus, values = sieve_row(p, last, h, U, Y, primes, prime,
                                                       mobius(50), chi, psi)
                expected = np.zeros(13, dtype=complex)
                counts = np.zeros(3, dtype=int)
                for n in range(p, last+1):
                    b = p*n+h
                    if gcd(n*b, 1080) != 1:
                        continue
                    a, c = int(len(factors(n)) == 1), int(len(factors(b)) == 1)
                    d, e = small(n, U), small(b, Y)
                    counts += [a*c, a*max(e-c, 0), a*max(c-e, 0)]
                    expected[:7] += chi[n % 1080]*np.array(
                        [a*c, -a*(e-c), (d-a)*(e-c), a*e, d*c, d*e, a*(1-c)])
                    expected[7:] += a*c*psi[:, b % 1080]
                self.assertEqual(list(counts), [hits, plus, minus])
                np.testing.assert_allclose(values, expected, atol=1e-10)

    def test_factorization(self):
        from single_twist import mobius
        mu = mobius(30)
        for Y in (1, 3, 7, 11):
            for t in range(Y**3+1, 3001):
                D = small(t, Y)-int(len(factors(t)) == 1)
                split = [d for d in divisors(t) if min(d, t//d) > Y]
                if D:
                    self.assertTrue(split)
                total = 0.
                for d in split:
                    c = sum(mu[a]*mangoldt(d//a) for a in divisors(d)
                            if a <= Y and d//a <= Y)
                    total += c + small(d, Y)*mangoldt(t//d)
                self.assertAlmostEqual(total/log(t), small(t, Y)-mangoldt(t)/log(t))
        self.assertEqual(small(7*11*101, 11), -1)

    def test_local(self):
        from single_twist import MOD, character, local
        chi = character(0, 2, 2)
        n = np.arange(MOD)
        for p in (47, 53):
            for h in (2, -2):
                valid = np.gcd(n*(p*n+h), MOD) == 1
                for d in range(6, MOD+1, 6):
                    k = d//6
                    i = n[valid & valid[(n+d) % MOD]]
                    real = (chi[i]*chi[(i+d) % MOD].conjugate()).real.mean()
                    weights = np.zeros(k)
                    weights[-1] = .5
                    self.assertAlmostEqual(local(p, h, weights, np.ones(k+1), 1.)[2], real)

    def test_archive(self):
        old = {(r['P'], r['side'], r['k']): r for r in read('binary_ternary')}
        rows = read('single_twist')
        self.assertEqual(len([r for r in rows if r['sample'] == 'all']), 10)
        for r in rows:
            self.assertAlmostEqual(float(r['transport_error']), 0., places=9)
            self.assertAlmostEqual(float(r['pr']), float(r['one_error']))
            self.assertAlmostEqual(float(r['energy'])-float(r['diagonal']),
                                   float(r['residual'])+float(r['model_twist']))
            self.assertLessEqual(float(r['abs_twist'])**2,
                                 float(r['energy'])*int(r['rows'])/float(r['weight'])+1e-9)
            self.assertLessEqual(float(r['both_error']),
                                 sum(float(r[a]) for a in ('pr', 'rp', 'rr'))+1e-9)
            ref = (4*float(r['model30'])-float(r['model6']))/3
            self.assertLessEqual(abs(float(r['model_twist'])-ref), float(r['model_split_L1'])+1e-9)
            if r['sample'] == 'all':
                for k in ('6', '30'):
                    s = old[r['P'], r['side'], k]
                    self.assertEqual((r['rows'], r['hits']), (s['rows'], s['hits']))
                    self.assertAlmostEqual(float(r['model'+k]), float(s['model6']))
                    self.assertAlmostEqual(float(r['diagonal']), float(s['diagonal']))
