"""Direct tests of lift variance and the coprime divisor switch."""
from fractions import Fraction
from itertools import product
from math import gcd, prod
import unittest

import numpy as np

from lift_variance import profile
from test_mixed import factors
from test_prime_steps import read
from test_single_twist import divisors
from survival import primes_through


def supported_part(n, D):
    """Strip every power of the primes in D, including repeated powers."""
    assert n > 0
    t = n
    while gcd(t, D) > 1:
        t //= gcd(t, D)
    return n//t, t


def switch(n, D, Q):
    """Exact signed sharp-window identity, returned as its three terms."""
    assert n > 0
    _, t = supported_part(n, D)
    actual = sum(int(n % q == 0)-Fraction(1, q)
                 for q in range(Q+1, 2*Q+1) if gcd(q, D) == 1)
    # Q < t/w <= 2Q includes w=t/(2Q) and excludes w=t/Q.
    sw = sum(int(n % w == 0)-Fraction(1, w)
             for w in range((t+2*Q-1)//(2*Q), (t+Q-1)//Q) if gcd(w, D) == 1)
    means = (sum(Fraction(1, w) for w in range(max(1, t//(2*Q)), t//Q+1)
                 if gcd(w, D) == 1 and Q*w < t <= 2*Q*w)
             - sum(Fraction(1, q) for q in range(Q+1, 2*Q+1) if gcd(q, D) == 1))
    return actual, sw, means


class LiftTests(unittest.TestCase):
    def test_strip_and_switch(self):
        self.assertEqual(supported_part(2**9 * 3**4 * 35, 12), (2**9 * 3**4, 35))
        for D in (1, 6, 12, 35, 77):
            for Q in (3, 10, 23):
                for n in range(1, 376):
                    a, b, c = switch(n, D, Q)
                    self.assertEqual(a, b+c)

    def test_truncated_sieve(self):
        for D in (7*11, 6*8, 3*5*13):
            for n in range(1, 260):
                G = supported_part(n, D)[0]
                if G > 25:
                    continue
                chosen = {}
                for g in divisors(n):
                    if g > 25 or any(D % p for p in factors(g)):
                        continue
                    s = 0
                    for a in divisors(D):
                        f = factors(a)
                        if a <= 25 and n % (g*a) == 0 and len(f) == len(set(f)):
                            s += (-1)**len(f)
                    if s:
                        chosen[g] = s
                self.assertEqual(chosen, {G: 1})

    def test_nonzero_moment(self):
        # Direct orthogonality and the switched formula on the same tuples.
        pairs = [(3, 1), (4, 2), (5, 1), (6, 2)]
        Q = 13
        for j in (2, 3):
            direct = 0.
            for q in range(Q+1, 2*Q+1):
                z = np.arange(1, q)
                f = sum(np.exp(2j*np.pi*z*(pow(d, -1, q)*k % q)/q)
                        for d, k in pairs if gcd(q, d) == 1)
                direct += (abs(f)**(2*j)).sum()/q
            total = 0
            for row in product(pairs, repeat=2*j):
                D = prod(d for d, k in row)
                n = abs(sum((1 if i < j else -1)*k*(D//d)
                            for i, (d, k) in enumerate(row)))
                if n == 0:
                    total += sum(1-Fraction(1, q) for q in range(Q+1, 2*Q+1)
                                 if gcd(q, D) == 1)
                else:
                    _, b, c = switch(n, D, Q)
                    total += b+c
            self.assertAlmostEqual(direct/float(total), 1., places=10)

    def test_lifts(self):
        for p, M in ((17, 18), (19, 24), (31, 30)):
            q = M*p
            for _, _, sample, A, _, K, size, _, _, variance, _ in profile(p, M):
                ps = set(primes_through(2*A))
                freq = [k*pow(d, -1, q) % q for d in range(A+1, 2*A+1)
                        if gcd(d, q) == 1 and (sample == "unit" or d in ps)
                        for k in range(K+1, 2*K+1)]
                N = [0]*q
                for a, b in product(freq, repeat=2):
                    N[(a+b) % q] += 1
                center = sum(sum(N[b::M])**2 for b in range(M))
                self.assertEqual(size, sum(N))
                self.assertAlmostEqual(float(variance), sum(n*n for n in N)-center/p)

    def test_archive(self):
        rows = read("lift_variance")
        self.assertEqual(len(rows), 12)
        for row in rows:
            self.assertEqual(int(row["q"]), 1080*int(row["p"]))
            self.assertEqual(int(row["ordered_pairs"]),
                             (int(row["d_count"])*int(row["K"]))**2)
            self.assertTrue(0 < float(row["zero_share"]) < float(row["removed_share"]) < 1)
            self.assertAlmostEqual(float(row["variance"])/int(row["q"])**1.5,
                                   float(row["variance_over_q_1p5"]))
