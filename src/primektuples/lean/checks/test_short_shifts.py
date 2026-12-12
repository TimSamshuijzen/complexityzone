"""Cross-check short shifts and within-cell projection by direct counting."""
import csv
from importlib.util import find_spec
from math import log, prod
from pathlib import Path
import unittest

import numpy as np

from test_mixed import factors


def data(name):
    with Path(__file__).with_name(name+'.csv').open() as source:
        return list(csv.DictReader(source))


def tests_at(b):
    fs = factors(b)
    if len(set(fs)) != 2:
        return np.array([int(len(fs) == 1), 0., 0.])
    d = min(p**fs.count(p) for p in set(fs))
    w = 2*log(d)/log(b)
    return np.array([0., w if len(fs) == 2 else 0., w])


@unittest.skipUnless(find_spec('numba'), 'Numba required for the fast counter')
class ShortShiftsTests(unittest.TestCase):
    def test_partner_counts_and_scores(self):
        from short_shifts import hits, tables, totals, local_series, SERIES
        from survival import primes_through
        P = 41
        prime, score = tables(P)
        series = local_series(prime)
        for j, v in enumerate(series):
            expected = prod((p-1)/(p-2) for p in set(factors(2*j+1)))
            self.assertAlmostEqual(v/SERIES, expected)
        shifts = np.array(primes_through(P)[2:], dtype=np.int64)
        for sign in (-1, 1):
            trials = [25, 35, 77, 143, 169, 899, 1369, 1679]
            partners = np.array([c+2*sign for c in trials], dtype=np.int64)
            counts = hits(partners, shifts, sign, len(prime))
            direct = np.zeros_like(counts)
            scores = np.zeros(3)
            for c in trials:
                for l in shifts:
                    b = c+2*sign*int(l)
                    if b > 0:
                        direct[b//2] += 1
                        scores += tests_at(b)
            np.testing.assert_array_equal(counts, direct)
            actual, *_ = totals(counts, len(shifts), prime, score, series, P, .02)
            np.testing.assert_allclose(actual, scores/len(shifts), atol=1e-12)

    def test_direct_covariance(self):
        from short_shifts import tables, cell_baseline, at_two
        X = 31**2
        prime, score = tables(31)
        partners = np.array([3, 5, 11, 17, 25, 75, 91, 157, 903, 959], dtype=np.int64)
        for W, width in [(6, 12), (30, 240), (30, 300), (30, 1200)]:
            groups = {}
            for b in range(X):
                groups.setdefault((b//width, b % W), []).append(b)
            cov = np.zeros(3)
            for group in groups.values():
                F = np.array([float(b in partners) for b in group])
                G = np.array([tests_at(b) for b in group])
                cov += (F-F.mean()) @ (G-G.mean(axis=0))
            base = cell_baseline(partners, prime, score, X, width, W)
            np.testing.assert_allclose(at_two(partners, prime, score)-base, cov, atol=1e-12)

    def test_cell_model(self):
        from short_shifts import SERIES, cell_model, predictions
        P = 101
        b = np.array([25, 77, 101, 221, 997, 2001, 9911], dtype=np.int64)
        _, ordinary, full, _ = predictions(P, b, P)
        for W, sw in [(6, 1.5), (30, 1.5*15/16)]:
            got = cell_model(P, W, ordinary, full)
            values = np.zeros(2)
            for t in b:
                for d in range(3, P, 2):
                    fs = factors(d)
                    if d*d < t and len(set(fs)) == 1:
                        p = fs[0]
                        rho = (p-1)/(p-2) if W % p == 0 else 1.
                        w = 2*log(d)*rho/(d*log(t/d)*log(t))
                        values[int(d != p)] += w
            values /= sum(1/log(t) for t in b)
            expected = sw/SERIES*np.array([1., values[0], values.sum()])
            np.testing.assert_allclose(got, expected, rtol=1e-11)

    def test_prime_step(self):
        from short_shifts import SERIES, cell_model, predictions
        P = 101
        b = np.array([25, 77, 101, 221, 997, 2001, 9911], dtype=np.int64)
        _, ordinary, full, _ = predictions(P, b, P)
        before = cell_model(P, 6, ordinary, full)
        after = cell_model(P, 30, ordinary, full)
        u = np.zeros(3)
        for t in b:
            d = 5
            while d*d < t:
                w = 2*log(d)/(d*log(t/d)*log(t))
                u[1] += w*(d == 5)
                u[2] += w
                d *= 5
        u /= sum(1/log(t) for t in b)
        predicted = (before-5*1.5/SERIES*u)/16
        np.testing.assert_allclose(before-after, predicted, rtol=1e-10)
        rows = data('short_cells')
        coarse = {(r['P'], r['side'], r['width']): r for r in rows if r['W'] == '6'}
        for fine in rows:
            if fine['W'] == '30':
                old = coarse[fine['P'], fine['side'], fine['width']]
                for test in 'MDE':
                    delta = float(fine[test+'cov'])-float(old[test+'cov'])
                    change = float(old[test+'base'])-float(fine[test+'base'])
                    self.assertAlmostEqual(delta, change, delta=3e-10)

    def test_saved_counts(self):
        from short_shifts import SERIES
        mixed = {(r['P'], r['side'], r['pct']): r for r in data('mixed')}
        det = {(r['P'], r['side'], r['pct']): r for r in data('determinant')
               if r['gaps'] == '2'}
        shifts, cells = data('short_shifts'), data('short_cells')
        self.assertEqual((len(shifts), len(cells)), (48, 108))
        for r in shifts+cells:
            k = r['P'], r['side'], r['pct']
            ref = mixed[k]
            m = int(ref['mixed'])/(float(ref['sum_invlog'])*SERIES)
            self.assertAlmostEqual(float(r['M2']), m, delta=2e-10)
            if k in det:
                self.assertAlmostEqual(float(r['D2']), float(det[k]['ordinary']), delta=2e-10)
                self.assertAlmostEqual(float(r['E2']), float(det[k]['full']), delta=2e-10)
            for test in 'MDE':
                self.assertGreater(float(r[test+'model']), 0.)
                if 'W' in r:
                    total = float(r[test+'base'])+float(r[test+'cov'])
                    self.assertAlmostEqual(float(r[test+'2']), total, delta=2e-10)


if __name__ == '__main__':
    unittest.main()
