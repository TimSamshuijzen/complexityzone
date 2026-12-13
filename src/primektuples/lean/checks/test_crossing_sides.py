"""Verify the side projection identity against the actual crossing sets."""
import csv
from pathlib import Path
import unittest

import numpy as np

from crossing_sides import coefficients, projections, calculate


def direct(v, w):
    K = len(v)
    cells = list(np.ndindex(K, K))
    sides = {z: {a for a in cells if (a[0] == z[0]) != (a[1] == z[1])} for z in cells}
    before = after = count = 0
    for z in cells:
        for t in cells:
            if z[0] == t[0] or z[1] == t[1]:
                continue
            A, B = sides[z], sides[t]
            before += sum(v[a] for a in A)*sum(w[b] for b in B)
            after += sum(v[a] for a in A-B)*sum(w[b] for b in B-A)
            count += 1
    return np.array([before, before-after, after])/count


class CrossingSideTests(unittest.TestCase):
    def test_spectral_identity(self):
        rng = np.random.default_rng(2026)
        for K in (3, 5, 8):
            v, w = rng.normal(size=(2, K, K))
            np.testing.assert_allclose(projections(v, w) @ coefficients(K),
                                       direct(v, w), atol=1e-12)

    def test_only_shared_cells_survive_in_the_independent_model(self):
        for K in (4, 6):
            basis = np.eye(K*K).reshape(-1, K, K)
            summed = projections(basis, basis).sum(axis=0) @ coefficients(K)
            np.testing.assert_allclose(summed, [2, 2, 0], atol=1e-12)

    def test_archive(self):
        with Path(__file__).with_name("crossing_sides.csv").open(newline="") as src:
            data = list(csv.DictReader(src))
        for K in (5, 6, 8):
            rows = [r for r in data if int(r["K"]) == K]
            self.assertEqual([r["pair"] for r in rows], ["same_tt", "same_tr", "distinct_tr"])
            mat = np.array([list(r.values())[4:] for r in rows], float)
            np.testing.assert_allclose(mat[:, 0], mat[:, 1]+mat[:, 2])
            if K == 5:
                count, new, model = calculate(K, 631)
                self.assertEqual(count, int(rows[0]["vectors"]))
                np.testing.assert_allclose(mat, np.column_stack((new, model)), atol=1e-12)


if __name__ == "__main__":
    unittest.main()
