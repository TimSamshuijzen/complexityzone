"""Direct checks of the local power formulas and the two numerical tables."""
import csv
from importlib.util import find_spec
from math import gcd, sqrt
from pathlib import Path
import unittest

import numpy as np

from test_accumulation import characters
from test_equal_conductor import primitive_at


def rows(name):
    with Path(__file__).with_name(name+'.csv').open() as source:
        return list(csv.DictReader(source))


def kl(p, r):
    """Normalized sums without the conventional sign, by convolution."""
    e = np.exp(2j*np.pi*np.arange(p)/p)
    v = e.copy()
    v[0] = 0.
    for _ in range(1, r):
        w = np.zeros(p, dtype=complex)
        for a in range(1, p):
            for b in range(1, p):
                w[a*b % p] += v[a]*e[b]/sqrt(p)
        v = w
    return v


@unittest.skipUnless(find_spec('numba'), 'Numba required for the phase counter')
class PhaseTests(unittest.TestCase):
    def test_quadratic_and_zero(self):
        from jacobi_phases import local
        for p in (5, 7, 11, 13, 17, 19, 23):
            n = p-1
            for h in (2, -2):
                k = local(p, h, (2, 0, -1, 1, -2))
                counts = np.zeros((p, p), dtype=int)
                for r in range(p):
                    for s in range(p):
                        counts[r*s % p, (r+h)*(s+h) % p] += 1
                for x in range(1, p):
                    for y in range(1, p):
                        disc = ((y-x-h*h)**2-4*h*h*x) % p
                        num = sum(a*a % p == disc for a in range(p))
                        self.assertEqual(num, counts[x, y])
                        edge = (x == h*h % p)+(y == h*h % p)+(x == y)
                        pred = (num-1+2*p/n**2-edge/n)/sqrt(p)
                        self.assertAlmostEqual(k[x, y, 0], pred, places=12)
                        z0 = (x == y == 1)-((x == 1)+(y == 1)+(x == y))/n+2/n**2
                        self.assertAlmostEqual(k[x, y, 1], sqrt(p)*z0, places=12)
                        a, b = pow(x, -1, p), pow(y, -1, p)
                        self.assertAlmostEqual(k[x, y, 2], k[a, b, 3], places=12)
                        self.assertAlmostEqual(k[x, y, 4], k[a, b, 0], places=12)
                        self.assertEqual((a+h-b) % p == 0, ((1+h*x)*(1-h*y)-1) % p == 0)

    def test_kloosterman_formula(self):
        from jacobi_phases import local
        for p in (5, 7, 11, 13, 17):
            n = p-1
            u = np.arange(1, p)
            chi = characters(p)
            gauss = chi @ np.exp(2j*np.pi*np.arange(p)/p)
            i, j = np.indices((n, n))
            bad = (i == 0) | (j == 0) | ((i+j) % n == 0)
            for h in (2, -2):
                z = (chi[:, -h % p, None]*chi[None, :, h % p]*gauss[:, None]*
                     gauss[None, :]*gauss[(i+j) % n].conj()/p**1.5)
                for r in (2, 3, 4, 5):
                    direct = local(p, h, (r,))[:, :, 0]
                    correction = sqrt(p)*(chi.conj().T @ (bad*z**r) @ chi.conj())/n**2
                    f = kl(p, r)
                    left = f[np.outer(u, u)*pow(-h, -r, p) % p]
                    right = f[np.outer(u, u)*pow(h, -r, p) % p]
                    complete = (left*f[1:].conj()) @ right.T/p
                    np.testing.assert_allclose(direct[1:, 1:]+correction[1:, 1:],
                                               complete, atol=1e-12)

    def test_composite_phase_and_split(self):
        from jacobi_phases import POWERS, make_local, moments
        from jacobi_groups import group_kernels, split
        W = 210
        primes = np.array([3, 5, 7])
        h = -2
        table = characters(W)
        u = np.array([x for x in range(W) if gcd(x, W) == 1])
        prodchar = table[:, None, :]*table[None, :, :]
        keep = np.ones(prodchar.shape[:2], dtype=bool)
        for p in primes:
            a = primitive_at(table, W, int(p))
            keep &= a[:, None] & a[None, :]
            keep &= primitive_at(prodchar, W, int(p)) == (p != 3)
        z = (table[:, u] @ table[:, (u+h) % W].T)[keep]/sqrt(W//6)
        np.testing.assert_allclose(abs(z), 1., atol=1e-12)
        i, j = np.where(keep)
        c = np.array([11, 13, 17, 19, 23, 31])
        b = np.array([1, 11, 17, 29, 47, 53, 121, 131])
        v = np.ones((len(b), 3))
        v[:, 0] = np.arange(len(b))
        save = np.array([False, False, True])
        for twist in (1, 11, 97):
            inv = np.array([pow(twist, -1, int(p)) for p in primes])
            coeff = ((table[:, c].conj().sum(axis=1))[i]*(table[:, b].conj() @ v[:, 0])[j]*
                     prodchar[i, j, twist]*sqrt(W//6)/len(u)**2)
            result = moments(c, b, v, primes, inv, 3, make_local(primes, h), save)[-1, 0]
            direct = [np.sum(coeff*z**r) for r in POWERS]
            np.testing.assert_allclose(result, direct, atol=1e-11)
            # Group B consists of 5 alone. Compute its phase by restricting
            # the characters to residues equal to 1 at the other primes.
            lift = [next(x for x in range(W) if x % 5 == y and x % 42 == 1)
                    for y in range(5)]
            z_b = sum(table[i, lift[y]]*table[j, lift[(y+h) % 5]] for y in range(5))/sqrt(5)
            z_a = z/z_b
            expected = [np.sum(coeff*x*y) for x in (z_a.real, 1j*z_a.imag)
                        for y in (z_b.real, 1j*z_b.imag)]
            four = moments(c, b, v, primes, inv, 3, group_kernels(primes, h), save)[-1, 0]
            np.testing.assert_allclose(split(four), expected, atol=1e-11)

    def test_saved_results(self):
        table = rows('jacobi_phases')
        groups = rows('jacobi_groups')
        self.assertEqual((len(table), len(groups)), (318, 120))
        index = {(r['P'], r['test'], r['h'], r['u'], r['extra']): r for r in table}
        self.assertEqual(len(index), len(table))
        for r in rows('equal_conductor'):
            h = int(r['h'])
            v = index[r['P'], r['test'], str(2 if h > 0 else -2), str(abs(h)//2), r['extra']]
            self.assertEqual(r['W'], v['W'])
            self.assertAlmostEqual(float(r['top']), float(v['m1']), delta=2e-10)
        for r in groups:
            v = index[r['P'], r['test'], r['h'], r['u'], r['extra']]
            self.assertAlmostEqual(float(r['forward']), float(v['m1']), delta=2e-10)
            self.assertAlmostEqual(float(r['reverse_both']), float(v['m-1']), delta=2e-10)
            self.assertAlmostEqual(sum(float(r[k]) for k in ('CC', 'CS', 'SC', 'SS')),
                                   float(r['forward']), delta=3e-10)


if __name__ == '__main__':
    unittest.main()
