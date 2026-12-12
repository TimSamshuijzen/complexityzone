"""Direct character inversion and local-kernel checks for equal conductors."""
import csv
from importlib.util import find_spec
from math import gcd, prod
from pathlib import Path
import unittest

import numpy as np

from test_accumulation import characters
from survival import primes_through


def primitive_at(table, W, p):
    """Test the restriction to the p-component of the units."""
    subgroup = [u for u in range(1, W) if gcd(u, W) == 1 and (u-1) % (W//p) == 0]
    return np.any(abs(table[..., subgroup]-1) > 1e-8, axis=-1)


@unittest.skipUnless(find_spec('numba'), 'Numba required for the local-kernel counter')
class EqualConductorTests(unittest.TestCase):
    def test_inverse_transform(self):
        from equal_conductor import kernels
        for W in (30, 210):
            primes = [p for p in primes_through(W) if p > 2 and W % p == 0]
            chi = characters(W)
            x = np.array([a for a in range(W) if gcd(a, W) == 1])
            for g in range(1, W, 2):
                if W % g:
                    continue
                q = W//g
                psi = characters(q)
                lift = psi[:, np.arange(W) % q]
                pair = chi[:, None, :]*lift[None, :, :]
                eq = np.ones(pair.shape[:2], dtype=bool)
                both = eq.copy()
                top = eq.copy()
                for p in primes:
                    a = primitive_at(chi, W, p)[:, None]
                    b = primitive_at(lift, W, p)[None, :]
                    eq &= a == b
                    both &= a & b
                    top &= primitive_at(pair, W, p) == (p != 3)
                y = np.array([a for a in range(W) if gcd(a, W) == g])
                for h in (2, -2, 22, -22):
                    r = x[(x+h) % g == 0]
                    J = chi[:, r] @ psi[:, ((r+h)//g) % q].T/(len(chi)*len(psi))
                    local = kernels(primes, h)
                    expected = np.ones((len(x), len(y), 3))
                    for i, p in enumerate(primes):
                        expected *= local[i, x[:, None] % p, y[None, :] % p]
                    for i, mask in enumerate((eq, both, both & top)):
                        actual = chi[:, x].conj().T @ (J*mask) @ psi[:, y//g].conj()
                        np.testing.assert_allclose(actual, expected[:, :, i], atol=1e-12)

    def test_local_weights(self):
        from equal_conductor import weights, kernels
        primes = primes_through(47)[1:]
        for p in primes:
            for h in (2, -2):
                funcs = kernels([p], h)[0]
                for x in range(1, p):
                    y = (x+h) % p
                    expected = weights([p]) if y else np.array([1/(p-1), 0., 0.])
                    np.testing.assert_allclose(funcs[x, y], expected, atol=1e-14)
                    for b in range(p):
                        if b != y:
                            self.assertLessEqual(max(abs(funcs[x, b])), 6/p)

    def test_centered_singular_values(self):
        for p in primes_through(47)[1:]:
            n = p-1
            r = np.arange(1, p)
            center = np.eye(n)-np.ones((n, n))/n
            for h in (2, -2):
                matrix = ((r[:, None]+h-r[None, :]) % p == 0).astype(float)
                singular = np.linalg.svd(center @ matrix @ center, compute_uv=False)
                np.testing.assert_allclose(singular, [1.]*(p-3)+[1/n, 0.], atol=1e-12)

    def test_diagonals_by_enumeration(self):
        from cancellation import trial_blocks
        from test_short_shifts import tests_at
        with Path(__file__).with_name('equal_conductor.csv').open() as source:
            rows = list(csv.DictReader(source))
        cache = {}
        for row in rows:
            P, h, W = (int(row[k]) for k in ('P', 'h', 'W'))
            key = P, h, W
            if key not in cache:
                sign = 1 if h > 0 else -1
                primes = primes_through(int(row['last']))[1:]
                values = np.zeros((3, 3))
                for original, _ in trial_blocks(P, int(h < 0), exponents=(99,)):
                    for t in original:
                        c = int(t)-2*sign
                        b = c+h
                        if gcd(c, W) != 1 or b <= 1 or b >= P*P:
                            continue
                        tests = tests_at(b)
                        local = prod(1/(p-1) if b % p == 0 else 1-2/(p-1)**2 for p in primes)
                        values[0] += tests
                        values[1] += tests*(gcd(b, W) == 1)
                        values[2] += local*tests
                cache[key] = values
            saved = [float(row[k]) for k in ('direct', 'unit', 'equal_diag')]
            np.testing.assert_allclose(cache[key][:, 'MDE'.index(row['test'])], saved,
                                       atol=1e-9, rtol=0.)

    def test_saved_diagonals(self):
        with Path(__file__).with_name('equal_conductor.csv').open() as source:
            rows = list(csv.DictReader(source))
        self.assertEqual(len(rows), 144)
        for row in rows:
            W = int(row['W'])
            primes = primes_through(int(row['last']))
            self.assertEqual(prod(primes), W)
            X = int(row['P'])**2
            self.assertGreaterEqual(W, X)
            if row['extra'] == '0':
                self.assertLess(W//primes[-1], X)
            for name in ('equal', 'both', 'top'):
                diag = float(row[name+'_diag'])
                off = float(row[name+'_off'])
                self.assertAlmostEqual(diag+off, float(row[name]), delta=3e-10)
                self.assertGreaterEqual(float(row[name+'_abs_off'])+1e-10, abs(off))
                if name != 'equal' or row['direct'] == row['unit']:
                    self.assertAlmostEqual(diag, float(row[name+'_weight'])*float(row['unit']),
                                           delta=3e-8)

    def test_finite_pairs(self):
        from equal_conductor import count, kernels, weights
        primes = np.array([3, 5, 7])
        h = -2
        c = np.array([5, 7, 11, 13, 17, 29])
        b = np.arange(1, 31, 2)
        values = np.ones((len(b), 3))
        result = count(c, b, values, h, primes, 2, kernels(primes, h))
        for i in range(2):
            ps = primes[:i+2]
            W = 2*prod(ps)
            matches = [x+h for x in c if gcd(x, W) == 1 and x+h in b]
            units = [y for y in matches if gcd(y, W) == 1]
            diagonal = sum(prod(1-2/(p-1)**2 if y % p else 1/(p-1) for p in ps)
                           for y in matches)
            expected = [len(matches), len(units), diagonal, *(len(units)*weights(ps)[1:])]
            np.testing.assert_allclose(result[i, 0, :5], expected)


if __name__ == '__main__':
    unittest.main()
