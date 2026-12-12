"""Direct checks of both orientations, including large proper divisors."""
import math
import unittest

import numpy as np

from mixed import PCT, local_coefficients, profile_mixed, threshold
from quadratic import joint_profiles, cells, PCT as GRID
from survival import primes_through


def factors(n):
    result = []
    d = 2
    while d*d <= n:
        while n % d == 0:
            result.append(d)
            n //= d
        d += 1
    if n > 1:
        result.append(n)
    return result


def direct(primes, D):
    answers = np.zeros((2, len(PCT), 6))
    for p, q in zip(primes[2:], primes[3:]):
        for a in range(p*p-2, q*q-2):
            for side in (0, 1):
                composite, partner = a+2*side, a+2-2*side
                fac = factors(composite)
                if len(fac) < 2:
                    continue
                rank = sum(fac[0]**100 > p**k for k in PCT)
                if not rank:
                    continue
                f = factors(partner)
                is_prime = len(f) == 1
                corr = 1/len(f) if not is_prime and len(set(f)) == 1 else 0
                short = tail = 0.
                for d in range(1, partner):
                    if partner % d:
                        continue
                    fs = factors(d)
                    if len(fs) != len(set(fs)):
                        continue
                    term = (-1)**len(fs)*math.log(partner//d)/math.log(partner)
                    if d <= D:
                        short += term
                    else:
                        tail += term
                answers[side, :rank] += [1, is_prime, short, corr, 1/math.log(partner), tail]
    return answers


class MixedTests(unittest.TestCase):
    def test_tail_and_higher_powers(self):
        primes = primes_through(47)
        for D in (1, 7, threshold(47), 47):
            _, got = profile_mixed(primes, D, block_size=150)
            expected = direct(primes, D)
            np.testing.assert_allclose(got, expected[:, :, :5], atol=1e-10)
            tail = got[:, :, 1]+got[:, :, 3]-got[:, :, 2]
            np.testing.assert_allclose(tail, expected[:, :, 5], atol=1e-10)

    def test_local_coefficients(self):
        # Directly count invertible residues, including the composite modulus 15.
        A = B = 0.
        for d in range(1, 50, 2):
            fac = factors(d)
            if len(fac) == len(set(fac)):
                phi = sum(math.gcd(a, d) == 1 for a in range(d))
                A += (-1)**len(fac)/phi
                B -= (-1)**len(fac)*math.log(d)/phi
            np.testing.assert_allclose(local_coefficients(d, primes_through(50)), (A, B),
                                       atol=1e-14)

    def test_diagonal_and_small_blocks(self):
        primes = primes_through(1009)
        expected, mixed = profile_mixed(primes, threshold(1009), block_size=40_000)
        _, e, hist = next(joint_profiles(primes, {1009}))
        self.assertAlmostEqual(e, expected)
        for i, k in enumerate(PCT):
            j = GRID.index(k)
            _, cp, pc, _ = cells(hist, j, j)
            self.assertEqual(list(mixed[:, i, 1]), [cp, pc])

    def test_threshold(self):
        for P in [7, 47, 101, 1009, 31607, 100003]:
            d = threshold(P)
            self.assertLessEqual(d**5, P**4)
            self.assertLess(P**4, (d+1)**5)


if __name__ == '__main__':
    unittest.main()
