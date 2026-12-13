"""Check both arithmetic roles, the primitive norm, and separation on the samples."""
import csv
from fractions import Fraction as Q
import io
from math import gcd, isqrt
from pathlib import Path
import unittest

import numpy as np

from common_heights import heights
from orbit_norms import distinguished, output, profile, representatives, samples
from scalar_ratios import powers
from separate_axes import layout


class OrbitNormTests(unittest.TestCase):
    def test_representatives(self):
        for p in (13, 31, 97, 631, 1297, 4099):
            h, g = heights(p), powers(p)
            for i, (u, v) in enumerate(representatives(p)):
                self.assertEqual(gcd(u, v), 1)
                self.assertEqual(max(u, v), h[g[i]])
                self.assertIn(u*pow(v, -1, p) % p, (g[i], p-g[i]))

    def test_norm_and_balance(self):
        for K, p, name, mass in samples():
            g = powers(p)
            n = p//2
            zeta = int(g[(p-1)//3])
            rows = list(distinguished(K, p, mass))
            h = heights(p)[g[:n]]
            band = (h > K) & (h <= isqrt(p)//2)
            centered = np.tile(mass.reshape(3, -1).mean(axis=0), 3)-mass
            private = np.tile(band.reshape(3, -1).sum(axis=0), 3)
            signed = 0.
            for j, k, i, u, v, a, b, c, d, x, y, P, Q0, nu, w in rows:
                self.assertEqual(i % (n//3), j)
                self.assertEqual(k, private[i])
                self.assertEqual(bool(band[i]), k == 1)
                self.assertAlmostEqual(w, centered[i], delta=1e-18)
                self.assertEqual(gcd(P, Q0), 1)
                self.assertEqual((P-zeta*Q0) % p, 0)
                self.assertEqual((P*P+P*Q0+Q0*Q0), p*nu)
                self.assertEqual((abs(P)*x*y, Q0*x*y), (b*c, a*d))
                self.assertEqual(gcd(abs(P)*x*y, Q0*x*y), x*y)
                self.assertLessEqual(nu*(x*y)**2, 3*p)
                for q in range(2, isqrt(nu)+1):
                    if nu % q == 0 and all(q % k for k in range(2, isqrt(q)+1)):
                        self.assertNotEqual(q % 3, 2)
                self.assertNotEqual(nu % 9, 0)
                signed += w if k == 1 else -w
            self.assertAlmostEqual(signed, centered[band].sum(), delta=1e-17)
            self.assertAlmostEqual(signed, mass @ (private/3-band), delta=1e-17)
            stats = profile(rows, p)
            self.assertAlmostEqual(stats[6], sum(sum(abs(r[-1]) for r in rows if r[13] == m)**2
                                               for m in set(r[13] for r in rows)), delta=1e-24)
            same, cross, loss, upper = stats[-4:]
            self.assertAlmostEqual(same-cross+loss, signed**2, delta=1e-24)
            self.assertLessEqual(abs(loss), upper+1e-24)
            if name == "distinct":
                direct = [0., 0., 0., 0.]
                for r in rows:
                    for s in rows:
                        det = r[11]*s[12]-s[11]*r[12]
                        self.assertEqual(det % p, 0)
                        b = int(r[1] != s[1])
                        a = r[-1]*s[-1]
                        if abs(det) <= p or abs(r[13]-s[13]) <= 1:
                            direct[2] += (-1)**b*a
                            direct[3] += abs(a)
                        else:
                            direct[b] += a
                np.testing.assert_allclose(direct, stats[-4:], atol=1e-26)

    def test_parallel_grid(self):
        K = 6
        left = {tuple(e) for e in layout(K)[3]}
        right = {tuple(e) for e in layout(K, parallel=True)[3]}
        self.assertEqual(len(left), 435)
        self.assertEqual(len(right), 15)
        self.assertFalse(left & right)
        self.assertEqual(left | right, {(z, w) for z in range(K*K) for w in range(z)
                                        if z//K != w//K and z % K != w % K})
        with Path(__file__).with_name("cubic_parallel.csv").open(newline="") as src:
            rows = list(csv.DictReader(src))
        for name in ("axes_x256", "distinct_x256"):
            x = np.array([float(r[name]) for r in rows])
            np.testing.assert_allclose(x, x[-np.arange(len(x))], atol=1e-22)
            self.assertGreater(np.linalg.norm(x), 1e-10)

    def test_archive(self):
        for details in (False, True):
            stream = io.StringIO()
            output(csv.writer(stream, lineterminator="\n"), details=details)
            label = "orbit_norms_detail.csv" if details else "orbit_norms.csv"
            with Path(__file__).with_name(label).open(newline="") as src:
                prev = list(csv.DictReader(src))
            got = list(csv.DictReader(io.StringIO(stream.getvalue())))
            self.assertEqual(len(got), len(prev))
            for a, b in zip(got, prev):
                self.assertEqual(a.keys(), b.keys())
                for k, v in a.items():
                    if k == "list":
                        self.assertEqual(v, b[k])
                    else:
                        np.testing.assert_allclose(float(v), float(b[k]), rtol=2.e-11, atol=1.e-28)

    def test_rates(self):
        u = Q(3829, 2640)
        self.assertEqual(u-Q(129, 80), Q(2, 3)-Q(4, 7)*u)
        self.assertEqual(u-Q(129, 80), -Q(107, 660))
        self.assertEqual(-Q(107, 660)+Q(3, 20), -Q(2, 165))
        self.assertLess(Q(31, 160)-Q(5, 21)+Q(1, 32), -Q(2, 165))
        self.assertLess(-Q(5, 21)+Q(9, 14)*Q(7, 20), -Q(1, 130))
        self.assertLess(Q(31, 160)-Q(5, 21)-Q(3, 28)*Q(7, 20)+Q(7, 100), -Q(1, 130))


if __name__ == "__main__":
    unittest.main()
