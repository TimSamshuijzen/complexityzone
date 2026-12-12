"""Direct residue, gcd, and accumulation checks on the full domain."""
import csv
from importlib.util import find_spec
from math import gcd, prod
from pathlib import Path
import unittest

import numpy as np

from test_short_shifts import tests_at
from survival import primes_through


def data(name):
    with Path(__file__).with_name(name+'.csv').open() as source:
        return list(csv.DictReader(source))


def characters(modulus):
    """Build the character table directly on a small squarefree modulus."""
    table = np.ones((1, modulus), dtype=np.complex128)
    for p in primes_through(modulus):
        if modulus % p:
            continue
        root = next(r for r in range(1, p) if
                    len({pow(r, j, p) for j in range(p-1)}) == p-1)
        local = np.zeros((p-1, p), dtype=np.complex128)
        for k in range(p-1):
            for j in range(p-1):
                local[k, pow(root, j, p)] = np.exp(2j*np.pi*k*j/(p-1))
        table = (table[:, None, :]*local[None, :, np.arange(modulus) % p]).reshape(-1, modulus)
    return table


class CharacterTests(unittest.TestCase):
    def test_shifted_character_expansion(self):
        for W in (30, 210):
            r = np.arange(W)
            chi = characters(W)
            n = len(chi)
            # Unequal residue weights on the two sides. Restrict c to units.
            f = ((r*r+5*r+1) % 17)*chi[0].real
            a = chi.conj() @ f
            primes = [p for p in primes_through(W) if W % p == 0 and p > 2]
            sw = 2*prod(1-1/(p-1)**2 for p in primes)
            for g in [1]+primes:
                q = W//g
                psi = characters(q)
                u = np.arange(q)
                b = ((7*u+3) % 13)*psi[0].real
                coeff = psi.conj() @ b
                rho = 1 if g == 1 else (g-1)/(g-2)
                for sign in (-1, 1):
                    for multiplier in (1, 11):
                        h = sign*2*multiplier
                        select = (r+h) % g == 0
                        y = ((r[select]+h)//g) % q
                        kernel = W/(n*len(psi))*(chi[:, select] @ psi[:, y].T)
                        self.assertAlmostEqual(abs(kernel[0, 0]-sw*rho), 0., delta=1e-12)
                        np.testing.assert_allclose(a @ kernel @ coeff,
                                                   W*(f[select] @ b[y]), atol=1e-8)
                        gcd_part = W*sum(f[t] for t in r if gcd(t+h, W) == g)*b.sum()/len(psi)
                        np.testing.assert_allclose((a @ kernel[:, 0])*coeff[0],
                                                   gcd_part, atol=1e-8)
                        if multiplier == 1:
                            original = kernel
                        else:
                            phase = chi[:, multiplier % W, None]*psi[None, :, multiplier % q]
                            np.testing.assert_allclose(kernel, original*phase, atol=1e-12)


@unittest.skipUnless(find_spec('numba'), 'Numba required for the fast counter')
class AccumulationTests(unittest.TestCase):
    def test_cells_including_singletons(self):
        from accumulation import project, tables, chain
        P = 31
        X = P*P
        prime, score = tables(P)
        b = np.array([3, 5, 11, 17, 25, 75, 91, 157, 903, 959], dtype=np.int64)
        direct = np.array([tests_at(n) for n in range(X)])
        F = np.isin(np.arange(X), b).astype(float)
        for _, W in chain(X):
            baseline, diag, self_weight = project(b, prime, score, X, W)
            cells = [np.arange(t % W, X, W) for t in b]
            np.testing.assert_allclose(baseline, sum(direct[s].mean(axis=0) for s in cells))
            np.testing.assert_allclose(diag, sum(direct[t]/len(s) for t, s in zip(b, cells)))
            self.assertAlmostEqual(self_weight, np.mean([1/len(s) for s in cells]))
            centered = np.zeros(3)
            for r in range(min(W, X)):
                f, g = F[r::W], direct[r::W]
                centered += (f-f.mean()) @ (g-g.mean(axis=0))
            np.testing.assert_allclose(direct[b].sum(axis=0)-baseline, centered, atol=1e-12)

    def test_gcd_group_sizes_and_local_step(self):
        from accumulation import tables, models, gcd_histogram, gcd_baselines
        P = 31
        X = P*P
        prime, score = tables(P)
        rows = list(models(prime, score, X))
        primes = np.array([p for p, _, _ in rows if p > 2], dtype=np.int64)
        b = np.array([9, 15, 25, 75, 91, 153, 165, 903, 959], dtype=np.int64)
        F = gcd_histogram(b, prime, score, X, primes, True)
        G = gcd_histogram(b, prime, score, X, primes, False)
        direct = {n: tests_at(n) for n in range(1, X, 2)}
        prev = None
        weights = {n: 2. for n in direct}
        for (p, W, model), estimate in zip(rows, gcd_baselines(F, G, X, primes)):
            grouped = np.zeros(3)
            for t in b:
                g = gcd(t, W)
                num = sum(gcd(n, W) == g for n in range(W))
                grouped += sum(v for n, v in direct.items() if gcd(n, W) == g)*W/(X*num)
            np.testing.assert_allclose(estimate, grouped, atol=1e-12)
            if prev is not None:
                part = sum(weights[n]*v for n, v in direct.items() if n % p == 0)/X
                np.testing.assert_allclose(prev-model, (prev-p*part)/(p-1)**2, atol=1e-12)
                for n in weights:
                    weights[n] *= (p/(p-1) if n % p == 0 else 1-1/(p-1)**2)
            np.testing.assert_allclose(model, sum(weights[n]*v for n, v in direct.items())/X)
            prev = model

    def test_saved_chain(self):
        ref = {(r['P'], r['side'], r['pct']): r for r in data('short_shifts')}
        rows = data('accumulation')
        self.assertEqual(len(rows), 104)
        for k, saved in ref.items():
            group = [r for r in rows if (r['P'], r['side'], r['pct']) == k]
            X = int(k[0])**2
            moduli = [int(r['W']) for r in group]
            self.assertLess(moduli[-2], X)
            self.assertGreaterEqual(moduli[-1], X)
            self.assertEqual(float(group[-1]['self_weight']), 1.)
            for i, r in enumerate(group):
                self.assertEqual(moduli[i], prod(primes_through(int(r['p']))))
                for t in 'MDE':
                    def val(row, key):
                        return float(row[t+key])
                    self.assertAlmostEqual(val(r, '2'), val(saved, '2'), delta=2e-10)
                    self.assertAlmostEqual(val(group[-1], 'diag'), val(saved, '2'), delta=2e-10)
                    self.assertAlmostEqual(val(r, 'base')-val(r, '2'), val(r, 'tail'), delta=2e-10)
                    self.assertAlmostEqual(sum(val(s, 'step') for s in group[i+1:]),
                                           val(r, 'tail'), delta=6e-10)
                    self.assertAlmostEqual(sum(val(s, 'pred_step') for s in group[i+1:]),
                                           val(r, 'model')-val(group[-1], 'model'), delta=6e-10)
                    if i == 0:
                        self.assertAlmostEqual(val(r, 'model'), val(r, 'gcd'), delta=2e-10)


if __name__ == '__main__':
    unittest.main()
