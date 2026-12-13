"""Verify the rectangle identities and the large-fibre split on actual lags."""
from itertools import product
from math import gcd, isqrt
from pathlib import Path
import unittest

import numpy as np

from direction_moment import active_forms
from large_height import band_moments, heavy_lags, sample_data, split
from large_height_fibres import fibre_moments, single_split
from partial_triples import masks
from scalar_ratios import powers


def corners(f):
    n = len(f)
    h = f[(np.arange(n)[:, None]+np.arange(n)) % n]*f
    return np.array([np.mean(h*np.roll(h, -j, axis=1), axis=1) for j in range(n)])


class LargeHeightTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.shells = np.loadtxt(Path(__file__).with_name("large_height_shells.csv"),
                                delimiter=",", skiprows=1)

    def test_derivative_fourth_moment(self):
        p, K = 127, 2
        g = powers(p)
        test, _ = masks(K, p, g)
        f = np.tile(test/3., 2)
        c = corners(f)
        np.testing.assert_allclose((c**2).mean(axis=0), band_moments(K, p), atol=1e-15)
        np.testing.assert_allclose(c, c.T, atol=1e-15)
        # Each slice of the square has nonnegative Fourier coefficients.
        spec = np.fft.fft(c*c, axis=0)
        self.assertLess(np.max(abs(spec.imag)), 1e-14)
        self.assertGreaterEqual(spec.real.min(), -1e-14)

    def test_numerator_exchange(self):
        p, K = 43, 1
        g = powers(p)
        test, _ = masks(K, p, g)
        f = np.tile(test/3., 2)
        n = len(f)
        log = {int(x): i for i, x in enumerate(g)}
        x = np.arange(n)[:, None]
        y = np.arange(n)[None, :]
        shifted = np.zeros((n, n))
        for j in range(3):
            for a, b in product(range(1, isqrt(p)//2+1), repeat=2):
                if gcd(a, b) > 1 or max(a, b) <= K:
                    continue
                t = log[a]-log[b]-j*(n//3)
                for pos in (t, t+n//2):
                    shifted += (-2 if j == 0 else 1)*f[(pos+x) % n]*f[(pos+y) % n]*f[(pos+x+y) % n]
        np.testing.assert_allclose(shifted/(3*n), corners(f), atol=1e-15)
        for a, b, d in product((1, 2, 3), repeat=3):
            h = np.roll(f, -log[a])*np.roll(f, -log[b])
            direct = np.mean(h[x]*h[y]*h[(x+y+log[d]) % n])
            coeff = np.fft.fft(h)/n
            inverse = np.fft.ifft(coeff*np.conj(coeff)**2)*n
            self.assertAlmostEqual(direct, inverse[log[d]].real, places=14)
            self.assertAlmostEqual(inverse[log[d]].imag, 0., places=14)

    def test_matrix_trace(self):
        # The two direction variables are independent, with the same scalar ratios.
        f = np.array([.5, 1., -1., 0., 0., -.5, .25, -.25])
        c = corners(f)
        n = len(f)
        indices = np.array([0, 1, 4])
        ratios = indices[None, :]-indices[:, None]
        rows = np.array([f[(i+ratios) % n] for i in range(n)])
        trace = []
        for a, b in product(rows, repeat=2):
            matrix = a*b
            fourth = np.sum((matrix @ matrix.T)**2)
            self.assertLessEqual(np.linalg.norm(matrix, 2)**4, fourth+1e-12)
            trace.append(fourth/len(indices)**4)
        sampled = np.mean(c[ratios.ravel()[:, None], ratios.ravel()]**2)
        self.assertAlmostEqual(np.mean(trace), sampled)
        mask = np.bincount(indices, minlength=n)/len(indices)
        bias = max(abs(np.fft.fft(mask)[1:]))
        self.assertLessEqual(sampled, (c**2).mean()+2*bias**2)

    def test_pruning_and_reversal(self):
        # Includes empty slots, parallel cells, two scales at one direction and
        # cancellation inside a fibre. Enumerate both anchor orders directly.
        rng = np.random.default_rng(1080)
        a = rng.normal(size=(8, 6))
        loc = np.arange(8)//2
        weights = rng.random(8)
        weights /= weights.sum()
        members = np.array([[0, 3, 5], [1, -1, -1], [2, 4, -1]])
        mask = rng.integers(-2, 3, size=(4, 3, 3)).astype(float)
        mask = mask+mask.transpose(0, 2, 1)
        for m in mask:
            np.fill_diagonal(m, 0.)
        labels = rng.integers(0, 12, size=(4, 3))
        for threshold in (0., .6, 1., 30.):
            got, freq = heavy_lags(a, loc, weights, mask, labels, members, threshold, 12)
            want = np.zeros(12)
            probabilities = np.zeros(3)
            for s, t in product(range(8), repeat=2):
                z = [a[s, m[m >= 0]] @ a[t, m[m >= 0]] for m in members]
                w = weights[s]*weights[t]
                probabilities += w*(np.abs(z) > threshold)
                for i, j in product(range(3), repeat=2):
                    if max(abs(z[i]), abs(z[j])) <= threshold:
                        continue
                    u, v = loc[s], loc[t]
                    r = (labels[v, j]-labels[v, i]-labels[u, j]+labels[u, i]) % 12
                    want[r] += w*z[i]*z[j]*mask[u, i, j]*mask[v, i, j]
            np.testing.assert_allclose(freq, probabilities, atol=1e-14)
            np.testing.assert_allclose(got, want, atol=1e-13)

    def test_shell_archive(self):
        lags = np.loadtxt(Path(__file__).with_name("direction_lags.csv"),
                          delimiter=",", skiprows=1)
        for K in (5, 6, 8):
            part = self.shells[self.shells[:, 0] == K]
            actual = lags[lags[:, 0] == K]
            self.assertEqual(part[:, 4].sum(), len(actual))
            self.assertEqual(set(part[:, 3]), set(actual[:, 5]))
            for row in part:
                lag = actual[actual[:, 5] == row[3]]
                self.assertEqual(row[4], len(lag))
                np.testing.assert_allclose(row[5:8], [lag[:, 7].sum(), abs(lag[:, 6]).sum(),
                                                     lag[:, 6].sum()], atol=1e-22, rtol=1e-11)
                np.testing.assert_allclose(row[7], row[8]+row[9], atol=1e-22)
                self.assertLessEqual(row[6], row[10]+row[11]+1e-22)
                self.assertLessEqual(row[10]+row[11], row[5]+1e-22)
            high = part[:, 3] > isqrt(int(part[0, 1]))//2
            self.assertTrue(np.any(high))
            self.assertTrue(np.all(part[:, 12] >= 0))

    def test_vector_diagonal(self):
        # Recover both the full and distinct-vector parts from independent draws.
        rng = np.random.default_rng(1080)
        amps = rng.normal(size=(11, 6))
        mass = rng.random(11)
        mass /= mass.sum()
        members = np.array([[0, 3, 5], [1, -1, -1], [2, 4, -1]])
        d, o = fibre_moments(amps, mass, members)
        diagonal = total = 0.
        for s, t in product(range(len(amps)), repeat=2):
            for m in members:
                z = m[m >= 0]
                u = amps[s, z]*amps[t, z]
                total += mass[s]*mass[t]*u.sum()**2
                diagonal += mass[s]*mass[t]*(u @ u)
        np.testing.assert_allclose([d, o], [diagonal, total-diagonal], atol=1e-14)

    def test_single_sample_cutoffs(self):
        K, p = 5, 631
        old = np.loadtxt(Path(__file__).with_name("large_height_fibres.csv"),
                         delimiter=",", skiprows=1)
        self.assertEqual(old.shape, (3, 8))
        self.assertEqual(old[2, 4], 0.)
        np.testing.assert_allclose(old[0], np.array([K, p, 7, *self.small_fibres()]),
                                   rtol=1e-10, atol=1e-19)

    @staticmethod
    def small_fibres():
        data, _ = sample_data(5, 631, False)
        return (*fibre_moments(data[0], data[2], data[5]),
                *single_split(5, 631, data, active_forms(5, 631)))

    def test_rebuild_small(self):
        rows, large, prob = split(5, 631, False)
        self.assertLess(prob.max(), .0001)
        self.assertGreater(prob.min(), 0.)
        for row in self.shells[self.shells[:, 0] == 5]:
            use = rows[:, 5] == row[3]
            heavy = large[use]
            small = rows[use, 6]-heavy
            np.testing.assert_allclose(row[8:12], [small.sum(), heavy.sum(), abs(small).sum(),
                                                   abs(heavy).sum()], atol=1e-20)


if __name__ == "__main__":
    unittest.main()
