"""Direct checks of the interval bound, numerator pairs and disjoint products."""
import csv
from fractions import Fraction as Q
import io
from itertools import combinations, product
from math import gcd, isqrt
from pathlib import Path
import unittest

import numpy as np

from numerator_sums import conflicts, fractions, moments, output, read
from rotation_denominators import bins
from scalar_ratios import powers


class NumeratorTests(unittest.TestCase):
    def test_interval_majorant(self):
        for K, p in ((2, 31), (3, 97), (4, 271)):
            J = isqrt(p)//2
            T = 1+p//(6*J)
            scalar = np.arange(1, K**2+1)
            freq = np.arange(1-T, T)
            chi = np.exp(2j*np.pi*np.arange(p)/p)
            kernel = abs(chi[np.outer(np.arange(T), np.arange(p)) % p].sum(axis=0))**2
            self.assertGreaterEqual(kernel[1:J+1].min(), T*T/4-1e-10)
            powers_t = T-abs(freq)
            products = np.outer(scalar, freq) % p
            mult = np.bincount(products.ravel(), minlength=p)
            self.assertEqual(mult[0], len(scalar))
            for tau in range(1, p):
                Y = np.array([(y-tau*x) % p for x, y in product(range(K, 2*K), repeat=2)])
                if 0 in Y or len(set(Y)) != K*K:
                    continue
                m = K+K//2
                shift = m*(1-tau)
                diff = (np.subtract.outer(Y, Y)+shift).ravel() % p
                self.assertTrue(np.all(np.bincount(diff, minlength=p)[Y] >= K**2/4))
                ft = abs(chi[np.outer(np.arange(p), Y) % p].sum(axis=1))**2
                self.assertAlmostEqual(ft.sum(), p*K*K, places=7)
                for c in (1, p-1, tau):
                    n = np.count_nonzero((np.outer(scalar, Y)*c-1) % p < J)
                    major = kernel[np.outer(scalar, diff)*c % p].sum()
                    self.assertLessEqual(n*K*K*T*T/16, major+1.e-7)
                    k = products*c % p
                    self.assertAlmostEqual(major, (chi[k*shift % p]*ft[k]*powers_t).sum().real,
                                           delta=1.e-7)
                    self.assertLessEqual(major, T*(len(scalar)*K**4 + mult[1:].max()*p*K*K)+1.e-7)

    def test_graph_algebra(self):
        rng = np.random.default_rng(1080)
        edges = list(combinations(range(4), 2))
        w = np.array([-3., 1., 4., 2.])
        for bits in product((False, True), repeat=6):
            C = np.eye(4, dtype=bool)
            for bit, (i, j) in zip(bits, edges):
                C[i, j] = C[j, i] = bit
            z = rng.permutation(w)
            s, _, _, b, t, q, d2, d4, defect, expected = moments(z, C)
            def direct(k):
                return sum(np.prod(z[list(a)]) for a in product(range(4), repeat=k)
                           if all(not C[i, j] for i, j in combinations(a, 2)))
            self.assertEqual(d2, direct(2))
            self.assertEqual(s**3-3*b*s+t, direct(3))
            self.assertEqual(d4, direct(4))
            self.assertEqual(defect + 4*t*s+q, expected)
            D = (C @ abs(z)).max()
            self.assertLessEqual(abs(t), 4*abs(z).sum()*D**2)
            self.assertLessEqual(abs(q), 38*abs(z).sum()*D**3)

    def test_numerators(self):
        band, data = read()
        K, p = 6, 1297
        mass = data["distinct"]*1.e9
        rows = fractions(K, p, band, mass)
        groups = bins(K, p, band, mass)
        g = powers(p)
        weights = dict(zip(np.minimum(g[:p//2], p-g[:p//2]), mass.ravel()))
        zeta = int(g[(p-1)//3])
        for u, v, _, _, a in rows:
            self.assertEqual(gcd(u, v), 1)
            h = u*pow(v, -1, p) % p
            t = [h*pow(zeta, j, p) % p for j in range(3)]
            x, y, z = (weights[min(i, p-i)] for i in t)
            self.assertAlmostEqual(a, (y+z-2*x)/3, places=12)
        for j in (1, 2):
            subset = [r for r in rows if r[2] == j]
            w = np.array([r[-1] for r in subset])
            C = conflicts(subset, "denominator")
            wd = groups[:, j-1, 1]
            _, _, off, b, t, q, *_ = moments(w, C)
            self.assertAlmostEqual(b, wd @ wd)
            self.assertAlmostEqual(t, 2*sum(wd**3))
            self.assertAlmostEqual(q, -6*sum(wd**4))
            self.assertAlmostEqual(off, sum(r[-1]*s[-1] for r, s in product(subset, repeat=2)
                                            if r[1] == s[1] and r[0] != s[0]))
            E = conflicts(subset, "endpoints")
            self.assertTrue(np.all(E[C]))
            np.testing.assert_array_equal(E, E.T)
            if j == 1:
                keep = [r for r in subset if r[1] not in (1, 13, 18)]
                self.assertAlmostEqual(sum(r[-1] for r in keep), .190152803569, places=10)
                self.assertAlmostEqual(sum(r[-1]*s[-1] for r, s in product(keep, repeat=2)
                                           if r[1] == s[1] and r[0] != s[0]), -3.140096880873, places=10)

    def test_archive(self):
        stream = io.StringIO()
        output(csv.writer(stream, lineterminator="\n"))
        actual = list(csv.DictReader(io.StringIO(stream.getvalue())))
        with Path(__file__).with_name("numerator_sums.csv").open(newline="") as src:
            reference = list(csv.DictReader(src))
        self.assertEqual(len(actual), 6)
        self.assertEqual(len(reference), len(actual))
        for a, b in zip(actual, reference):
            self.assertEqual(a.keys(), b.keys())
            for key in a:
                if key in ("K", "p", "occupancy", "rule", "fractions"):
                    self.assertEqual(a[key], b[key])
                else:
                    self.assertAlmostEqual(float(a[key]), float(b[key]), delta=2.e-8)
            self.assertAlmostEqual(float(a["defect"])+4*float(a["S"])*float(a["T"])+float(a["Q"]),
                                   float(a["twice_S4"]), delta=2.e-8)

    def test_symmetric_deletions(self):
        from numerator_sums import one_member_matrix, trim_output
        stream = io.StringIO()
        trim_output(csv.writer(stream, lineterminator="\n"))
        self.assertEqual(stream.getvalue(), Path(__file__).with_name("numerator_sums_trim.csv").read_text())
        a = one_member_matrix()
        np.testing.assert_allclose(a, a.T)
        np.testing.assert_array_equal(a.diagonal(), np.zeros(len(a)))
        b = a.sum(axis=0)
        t = a.copy()
        idx = [0, 12, 17]
        t[idx, :] = 0.
        t[:, idx] = 0.
        self.assertAlmostEqual(t.sum(), a.sum()-2*b[idx].sum()+a[np.ix_(idx, idx)].sum())
        self.assertAlmostEqual(t.sum(), -2.332808483099, places=10)
        # Exact averaging over all 2^18 subsets, batched to limit memory.
        lin2 = quad2 = var = mean = 0.
        size = 1 << len(a)
        for start in range(0, size, 4096):
            mask = (np.arange(start, start+4096)[:, None] >> np.arange(len(a))) % 2
            eps = 2*mask-1
            half = (mask @ a * mask).sum(axis=1)
            lin = eps @ b / 2
            quad = (eps @ a * eps).sum(axis=1)/4
            np.testing.assert_allclose(half-a.sum()/4, lin+quad, atol=1e-12)
            lin2 += lin @ lin
            quad2 += quad @ quad
            mean += half.sum()
            var += ((half-a.sum()/4)**2).sum()
        self.assertAlmostEqual(mean/size, a.sum()/4)
        self.assertAlmostEqual(lin2/size, b @ b/4)
        self.assertAlmostEqual(quad2/size, (a*a).sum()/8)
        self.assertAlmostEqual(var/size, (lin2+quad2)/size)

    def test_rates(self):
        for spacing, third, fourth in ((0, -Q(11, 30), -Q(19, 20)),
                                       (Q(1, 6), -Q(1, 30), -Q(9, 20))):
            self.assertEqual(Q(4, 5)+2*(spacing-Q(7, 12)), third)
            self.assertEqual(Q(4, 5)+3*(spacing-Q(7, 12)), fourth)
        self.assertLess(Q(23, 40)-Q(7, 12), -Q(1, 130))


if __name__ == "__main__":
    unittest.main()
