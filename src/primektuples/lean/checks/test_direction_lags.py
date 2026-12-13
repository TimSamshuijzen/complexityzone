"""Direct checks of the relative-direction calculation and the moment inequalities."""
from itertools import product
from pathlib import Path
import unittest

import numpy as np

from direction_lags import autocorrelation, orbit_heights, spectrum
from kloosterman_boxes import trace
from scalar_ratios import powers


class DirectionLagTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = np.loadtxt(Path(__file__).with_name("direction_lags.csv"),
                              delimiter=",", skiprows=1)

    def test_scale_and_direction_bounds(self):
        rng = np.random.default_rng(1080)
        # Different masses per direction and per scale, with zeros allowed.
        weights = rng.integers(0, 9, (11, 6)).astype(float)
        weights /= weights.sum()
        a = rng.normal(size=(11, 6, 8))
        H = (weights[:, :, None]*a**2).sum(axis=(1, 2))
        first = (weights[:, :, None]*abs(a)).sum()
        third = (weights[:, :, None]*abs(a)**3).sum()
        self.assertLessEqual(H.sum()**2, first*third)
        upper = np.einsum("ts,tsi,tsj->tij", weights, abs(a), abs(a))
        self.assertTrue(np.all((upper**2).sum(axis=(1, 2)) <= H**2))
        # Two arbitrary permutations at each block, with full scale pairs.
        restricted = 0.
        for i, j in product(range(8), repeat=2):
            z = upper[:, i, j]
            for _ in range(2):
                restricted += z @ z[rng.permutation(len(z))]
        self.assertLessEqual(restricted, 2*H.max()*H.sum())

    def test_fourth_moment_expansion(self):
        p = 43
        f = trace(p)
        # One anchor, two choices of each private coordinate.
        rows = np.array([[x+4*y for x in (1, a) for y in (1, b)]
                         for a, b in product((2, 3), repeat=2)])
        self.assertEqual(len(set(rows[:, -1])), 4)
        h = f[np.arange(1, p)[:, None, None]*rows % p].prod(axis=2)
        direct = ((h @ h.T)**4).sum()
        expanded = 0.
        for choices in product(range(4), repeat=4):
            single = h[:, choices].prod(axis=1)
            expanded += single.sum()**2
            # A private corner used once gives a singleton in the full label list.
            counts = np.bincount(choices, minlength=4)
            if np.any(counts == 1):
                ids = rows[list(choices)].ravel()
                self.assertTrue(any(np.sum(ids == v) == 1 for v in rows[counts == 1, -1]))
        np.testing.assert_allclose(direct, expanded, rtol=1e-12)

    def test_ratio_permutation_and_scales(self):
        # Directly enumerate all ordered samples without log coordinates.
        p = 43
        g = powers(p)
        log = {int(v): j for j, v in enumerate(g)}
        samples = []
        for t in range(1, p):
            a, b = (4-3*t) % p, (3-5*t) % p
            if a*b:
                ratio = b*pow(a, -1, p) % p
                for scale in (2, 5, 11):
                    samples.append((t, ratio, (scale*t) % 17-8))
        entries = np.zeros((2, p-1))
        direct = np.zeros_like(entries)
        permutation = {}
        for (t, r, u), (v, s, w) in product(samples, repeat=2):
            lag = s*pow(r, -1, p) % p
            direct[:, log[lag]] += (u*w, abs(u*w))
            permutation.setdefault((t, lag), set()).add(v)
        self.assertTrue(all(len(values) == 1 for values in permutation.values()))
        for _, r, u in samples:
            entries[:, log[r]] += (u, abs(u))
        for a, b in zip(entries, direct):
            np.testing.assert_allclose(autocorrelation(a[None, :]), b, atol=1e-10)
            self.assertEqual(b.sum(), a.sum()**2)

    def test_height_cosets(self):
        p = 631
        g = powers(p)
        heights = orbit_heights(p, g)
        roots = [r for r in range(1, p) if pow(r, 6, p) == 1]
        direct = np.full(p, p, dtype=int)
        for u, v in product(range(1, 27), repeat=2):
            for r in roots:
                w = r*u*pow(v, -1, p) % p
                direct[w] = min(direct[w], max(u, v))
        np.testing.assert_array_equal(heights, direct[g])

    def test_lag_archive(self):
        old = np.loadtxt(Path(__file__).with_name("direction_moment.csv"),
                         delimiter=",", skiprows=1)
        for K, p, count in [(5, 631, 7), (6, 1297, 11), (8, 4099, 1)]:
            rows = self.data[self.data[:, 0] == K]
            self.assertEqual(rows.shape, (p-1, 8))
            self.assertTrue(np.all(rows[:, 2] == count))
            np.testing.assert_array_equal(rows[:, 3], np.arange(p-1))
            np.testing.assert_array_equal(rows[:, 4], powers(p))
            np.testing.assert_array_equal(np.flatnonzero(rows[:, 5] == 1),
                                          np.arange(6)*((p-1)//6))
            y, envelope = rows[:, 6:].T
            np.testing.assert_allclose(rows[1:, 5:], rows[:0:-1, 5:], atol=y[0]*1e-12)
            self.assertTrue(np.all(abs(y) <= envelope+1e-25))
            self.assertLessEqual(envelope.max(), envelope[0])
            self.assertGreaterEqual(np.fft.rfft(y).real.min(), -y[0]*1e-12)
            if K <= 6:
                previous = old[old[:, 0] == K][0]
                np.testing.assert_allclose([y.sum(), y[0], y[1:].sum()],
                                           [previous[3], previous[4]+previous[5], previous[6]],
                                           atol=y[0]*1e-12)

    def test_rebuild_small_table(self):
        _, corr, bound, old, same_scale = spectrum(5, 631)
        small = self.data[self.data[:, 0] == 5]
        np.testing.assert_allclose(small[:, 6:], np.stack([corr, bound], axis=1),
                                   rtol=1e-9, atol=1e-21)
        np.testing.assert_allclose(same_scale, 1.4782340688572e-9, rtol=1e-10)
        self.assertGreater(old[3], 0.)


if __name__ == "__main__":
    unittest.main()
