"""Direct determinant, Poisson and fraction-energy checks for the prime pairs."""
from collections import Counter
from fractions import Fraction
from importlib.util import find_spec
from itertools import product
from math import gcd
import unittest

import numpy as np

from survival import primes_through
from test_prime_steps import read


class FractionTests(unittest.TestCase):
    def test_exact_and_modular_moments(self):
        # Repetitions include (1, 7) and (2, 14), with k possibly a nonunit.
        pairs = list(product(range(1, 5), (7, 11, 13, 14)))
        for j in (2, 3):
            fractions = Counter(sum(Fraction(k, x) for k, x in terms)
                                for terms in product(pairs, repeat=j))
            exact = sum(n*n for n in fractions.values())
            moduli = [9, 15, 17, 19, 23, 25, 27, 29, 31]
            for h in (2, -2):
                excess = 0
                for q in moduli:
                    z = np.arange(q)
                    values = [h*k*pow(x, -1, q) % q for k, x in pairs]
                    sums = Counter(sum(t) % q for t in product(values, repeat=j))
                    modular = sum(n*n for n in sums.values())
                    self.assertGreaterEqual(modular, exact)
                    wave = sum(np.exp(2j*np.pi*z*a/q) for a in values)
                    self.assertAlmostEqual((abs(wave)**(2*j)).mean()/modular, 1., places=11)
                    excess += modular-exact
                expected = 0
                for a, na in fractions.items():
                    for b, nb in fractions.items():
                        if a != b:
                            N = h*(a-b).numerator
                            expected += na*nb*sum(N % q == 0 for q in moduli)
                self.assertEqual(excess, expected)

    def test_row_prime_subtraction(self):
        for p, q in ((7, 7*8), (11, 11*15), (13, 13**2)):
            z = np.arange(q)
            terms = [(2*k*pow(d, -1, q) % q, (1j**k)*np.cos(d))
                     for d in range(7, 16) if gcd(d, q) == 1 for k in range(1, 5)]
            F = sum(a*np.exp(2j*np.pi*b*z/q) for b, a in terms)
            N = np.zeros(q, dtype=complex)
            for b, a in terms:
                for c, t in terms:
                    N[(b+c) % q] += a*t
            lifts = N.reshape(p, q//p)
            variance = (abs(lifts-lifts.mean(axis=0))**2).sum()
            restricted = (abs(F[z % p != 0])**4).sum()
            self.assertAlmostEqual(restricted/(q*variance), 1., places=11)

    def test_progression_and_phase(self):
        M = 1080
        for m, r in ((53*7, 607), (47*11, 7*89)):
            for h in (2, -2):
                for a in (0, 7, 421, 1079):
                    u = (-h*pow(m, -1, r)) % r
                    s = u+r*((a-u)*pow(r, -1, M) % M)
                    t = (m*s+h)//r
                    q = M*m
                    self.assertEqual(t % q, (m*a+h)*pow(r, -1, q) % q)
                    # Gaussian in x=ms. Compare (3) including the k=0 term.
                    width, center = .25*q*r, 1.73*q*r
                    x = m*s+q*r*np.arange(-5, 9)
                    direct = np.exp(-np.pi*((x-center)/width)**2).sum()
                    freq = np.arange(-24, 25)
                    phase = (m*a+h)*pow(r, -1, q) % q
                    series = np.exp(2j*np.pi*freq*(phase/q-(center+h)/(q*r))
                                    -np.pi*(width*freq/(q*r))**2).sum()
                    self.assertLess(abs(direct-width*series/(q*r)), 1e-11)


@unittest.skipUnless(find_spec('numba'), 'Numba required for the prime counter')
class DistinguishedTests(unittest.TestCase):
    def test_counter_by_inverses(self):
        from distinguished_primes import count, ranges
        from single_twist import character, MOD
        chi = character(0, 2, 2)
        P = 3163
        X = P*P
        v0, v1, e0, e1 = ranges(P)
        primes = np.array(primes_through(e1))
        prime = np.zeros(e1+1, dtype=np.bool_)
        prime[primes] = True
        for p in (1601, 1901, 2221):
            for v in range(v0+1, v1+1):
                if not prime[v]:
                    continue
                m = p*v
                for h in (2, -2):
                    res = count(p, v, h, X, e0, e1, primes, prime, chi)
                    classes = np.zeros(MOD, dtype=int)
                    legal, pair, mixed, twist = 0, 0.j, 0.j, 0.j
                    for e in primes[primes > e0].tolist():
                        s = (-h*pow(m, -1, e)) % e
                        if 5*X < 8*m*s <= 7*X:
                            classes[s % MOD] += 1
                            n = v*s
                            if gcd(n*(m*s+h), MOD) == 1:
                                legal += 1
                                pair += chi[v]*chi[e % MOD].conjugate()
                                mixed += chi[n % MOD]*chi[e % MOD].conjugate()
                                twist += chi[n % MOD]
                    np.testing.assert_array_equal(res[-1], classes)
                    np.testing.assert_allclose(res[:-1], [classes.sum(), legal, pair, mixed, twist],
                                               atol=1e-12)

    def test_archive(self):
        from distinguished_primes import ranges, experiment
        rows = read('distinguished_primes')
        self.assertEqual(len(rows), 10)
        for row in rows:
            P = int(row['P'])
            v0, v1, e0, e1 = ranges(P)
            primes = np.array(primes_through(e1))
            ps = primes[(2*primes > P) & (4*primes <= 3*P)]
            vs = primes[(primes > v0) & (primes <= v1)]
            es = primes[primes > e0]
            self.assertIn(P, primes)
            expected = P**2/4*(1./ps).sum()*(1./vs).sum()*(1./es).sum()
            self.assertAlmostEqual(float(row['main'])/expected, 1., places=9)
            self.assertLessEqual(abs(int(row['count'])/expected-1),
                                 float(row['abs_count_error'])+1e-9)
            self.assertLessEqual(float(row['pooled_ve']), float(row['abs_ve'])+1e-9)
            if P == 3163:
                fresh = experiment(P, 2 if row['side'] == 'CP' else -2)
                self.assertEqual(list(row.values()), list(map(str, fresh)))
