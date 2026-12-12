"""Direct checks of prime separations and residue energies."""
import csv
from importlib.util import find_spec
from math import gcd, log
from pathlib import Path
import unittest

import numpy as np

from survival import primes_through
from test_mixed import factors


def read(name):
    with Path(__file__).with_name(name+'.csv').open() as source:
        return list(csv.DictReader(source))


def ramanujan(q, k):
    return sum(np.cos(2*np.pi*a*k/q) for a in range(q) if gcd(a, q) == 1)


@unittest.skipUnless(find_spec('numba'), 'Numba required for the prime-step counter')
class PrimeStepTests(unittest.TestCase):
    def test_exact_steps(self):
        from prime_steps import measures, row
        from shared_prime import constants, ratios
        prod = constants(3001)
        primes = np.array(primes_through(241), dtype=np.int64)
        prime = np.zeros(242, dtype=np.bool_)
        prime[primes] = True
        for p, last in ((47, 51), (47, 193), (71, 240)):
            for h in (2, -2):
                start, hits, W = row(p, last, h, primes, prime, prod[0])
                n = np.arange(p, last+1)
                f = np.array([int(len(factors(int(x))) == len(factors(int(p*x+h))) == 1)
                              for x in n])
                self.assertEqual(list(np.nonzero(f)[0]+p), list(6*np.nonzero(hits)[0]+start))
                if not len(hits):
                    continue
                w = prod[0]*(p-1)/(p-2)/(np.log(n)*np.log(p*n+h))
                self.assertAlmostEqual(W, w.sum())
                raw, centered, full = measures(p, last, h, start, hits, W, primes, prod, 12)
                local, _ = ratios(p, len(f), primes, prod[1], prod[2])
                obs = np.zeros(12)
                adj = np.zeros(12)
                total = 0.
                for i in range(len(n)):
                    for j in range(i+6, len(n), 6):
                        gap = (j-i)//6
                        v = f[i]*f[j]
                        c = v-local[gap]*(f[i]*w[j]+w[i]*f[j]-w[i]*w[j])
                        total += 2*c/W
                        for r in set(factors(gap)):
                            k = gap//r
                            if k <= 12:
                                obs[k-1] += 2*k*log(r)*v
                                adj[k-1] += 2*k*log(r)*c/W
                np.testing.assert_allclose(raw, obs, atol=1e-10)
                np.testing.assert_allclose(centered, adj, atol=1e-10)
                self.assertAlmostEqual(total, full)
                indices = np.arange(len(n))
                gaps = np.abs(indices[:, None]-indices[None, :])
                kernel = np.where(gaps % 6 == 0, local[gaps//6], 0.)
                S = kernel @ w
                variance = (f.sum()-W)**2/W
                corrected = (variance-f.sum()/W-(w@S/W-W)
                             -2*((f-w)@(S-W))/W)
                self.assertAlmostEqual(corrected, full)

    def test_complete_period(self):
        from prime_steps import five
        hits = np.array([1., 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 1])
        energy = {}
        for q in (1, 2, 3, 4, 5, 6, 10, 12):
            transform = np.fft.fft(np.bincount(np.arange(len(hits)) % q,
                                                weights=hits, minlength=q))
            energy[q] = sum(abs(v)**2 for a, v in enumerate(transform) if gcd(a, q) == 1)
        self.assertAlmostEqual(energy[5], five(hits))
        for D in (1, 2, 3, 5, 6, 12):
            response = sum(energy[q]*sum(ramanujan(q, D*k)/ramanujan(q, 0)
                                        for k in range(1, 61))/60 for q in energy)
            self.assertAlmostEqual(response, D*sum(hits[a::D].sum()**2 for a in range(D)))
        for r in energy:
            for q in energy:
                value = sum(ramanujan(r, k)*ramanujan(q, k)/ramanujan(q, 0)
                            for k in range(60))/60
                self.assertAlmostEqual(value, float(q == r))

    def test_local_multiplier(self):
        from prime_steps import multipliers
        from shared_prime import constants
        primes = np.array(primes_through(503))
        kap = multipliers(primes, constants(503)[2], 180)
        for k, v in enumerate(kap, 1):
            direct = 1.
            for r in primes[2:]:
                direct *= r/(r-2) if k % r == 0 else 1-2/((r-1)*(r-2))
            self.assertAlmostEqual(v, direct)

    def test_archive(self):
        old = {(r['P'], r['side']): r for r in read('shared_prime')}
        rows = read('prime_steps')
        self.assertEqual(len(rows), len(old)*6)
        for r in rows:
            t = old[r['P'], r['side']]
            self.assertEqual((r['rows'], r['hits']), (t['rows'], t['hits']))
            self.assertAlmostEqual(float(r['weight']), float(t['weight']), places=6)
            v = float(r['variance'])
            self.assertAlmostEqual(v, float(t['variance'])*int(t['rows'])/float(t['weight']),
                                   places=8)
            self.assertGreaterEqual(float(r['energy5'])+1e-8, 2*float(r['raw_second'])/3)
            self.assertGreaterEqual(float(r['refined5'])+1e-8, 5*v/3)
            for x, y, d in (('avg', 'variance', 'L1'), ('avg', 'alt', 'centering_L1'),
                            ('avg', 'full', 'full_L1'), ('contrast5', 'energy5', 'contrast5_L1'),
                            ('multiple5_avg', 'refined5', 'multiple5_L1')):
                if r[x]:
                    self.assertLessEqual(abs(float(r[x])-float(r[y])), float(r[d])+1e-8)
