"""Independent local counts and checks of the separated divisor switch."""
from cmath import exp
from fractions import Fraction
from itertools import product
from math import comb, gcd, pi, prod, sqrt
import unittest

from local_densities import archive, coprime_bounds, lift_weight, local_probability
from survival import primes_through
from test_lift_variance import supported_part
from test_mixed import factors
from test_prime_steps import read
from test_single_twist import divisors


def numerator(ds, ks):
    return sum(k*prod(ds[:i]+ds[i+1:]) for i, k in enumerate(ks))


def direct(p, v, n):
    """Enumerate d, then count the kernel in k by its image size."""
    q = p**v
    total = 0
    for ds in product(range(q), repeat=n):
        if prod(ds) % p == 0:
            total += gcd(q, *(prod(ds[:i]+ds[i+1:]) for i in range(n)))
    return Fraction(total, q**(n+1))


class LocalTests(unittest.TestCase):
    def test_prime_powers(self):
        for p, v, n in [(2, 4, 2), (3, 2, 4), (2, 3, 4), (5, 1, 6), (2, 2, 6)]:
            self.assertEqual(local_probability(p, v, n), direct(p, v, n))
        for p, n in [(2, 4), (3, 4), (2, 6)]:
            rows = list(product(range(p), repeat=n))
            total = sum(numerator(ds, ks) % p == 0 for ds in rows
                        if prod(ds) % p == 0 for ks in rows)
            self.assertEqual(local_probability(p, 1, n), Fraction(total, p**(2*n)))

    def test_coprime(self):
        for n in (4, 6):
            exact = Fraction(1)
            for p in primes_through(103):
                rho = local_probability(p, 1, n)
                self.assertEqual(1-rho, Fraction((p-1)**n*(p+n), p**(n+1)))
                self.assertLessEqual(rho*p*p, comb(n+1, 2))
                exact *= 1-rho
            lo, hi = coprime_bounds(n, 103)
            self.assertLessEqual(lo, exact*(1-Fraction(comb(n+1, 2), 103)))
            self.assertLessEqual(exact, hi)
            lo, hi = coprime_bounds(n, 10**6)
            a, b = (40929909, 40930320) if n == 4 else (4034498, 4034584)
            self.assertLess(a, 10**9*lo)
            self.assertLess(10**9*hi, b)

    def test_valuation_weights(self):
        for n in (4, 6):
            for p in (2, 3, 17, 1009):
                t = 1/sqrt(p)
                partial = sum(t**(sum(v)+(sum(a > 0 for a in v) == 1))
                              for v in product(range(5), repeat=n) if any(v))
                s = sum(t**i for i in range(1, 5))
                self.assertAlmostEqual(partial, (1+s)**n-1-n*s+n*t*s, places=8)
                self.assertLess(partial, lift_weight(p, n))
                s = sum(t**i for i in range(1, 141))
                self.assertAlmostEqual((1+s)**n-1-n*s+n*t*s,
                                       lift_weight(p, n), places=8)

    def test_progressions(self):
        for ds, ks in [((6, 8), (2, -3)), ((7, 9), (3, -2)), ((9, 10), (6, -1))]:
            f = sum(Fraction(k, d) for d, k in zip(ds, ks))
            a, b = f.numerator, f.denominator
            for k in (-6, -1, 4, 5):
                seen = {}
                for d in range(1, 110):
                    v = a*d+k*b
                    if v == 0:
                        continue
                    g, u = supported_part(abs(v), prod(ds)*d)
                    t = v//g
                    self.assertEqual(u, supported_part(
                        abs(numerator(ds+(d,), ks+(k,))), prod(ds)*d)[1])
                    self.assertTrue(all(prod(ds)*k % p == 0 for p in factors(g)))
                    self.assertEqual(k % gcd(a, g), 0)
                    prev = seen.setdefault(g, t)
                    self.assertEqual((t-prev) % (abs(a)//gcd(a, g)), 0)

    def test_merged_phases(self):
        # Include single and repeated primes, full powers beyond v_p(D),
        # non-unit z, a real shift, and failed local divisibility tests.
        cases = [((6, 10, 7, 8), (3, 5, -2, -1)),
                 ((4, 5, 6, 7), (1, 5, -3, -2)),
                 ((3, 8, 4, 5, 9, 11), (1, 2, 1, -5, -2, -3))]
        for ds, ks in cases:
            D, N = prod(ds), numerator(ds, ks)
            G = supported_part(abs(N), D)[0]
            for l in set(divisors(G)+[1, 2, 4, 8, 16, 32, 3, 5, 6, 12, 15, 25]):
                ps = set(factors(l))
                parts = [supported_part(d, l) for d in ds]
                P = prod(c for c, x in parts)
                C = [P//c for c, x in parts]
                rs = [prod(p for p in ps if y % p) for y in C]
                if any(k % r for k, r in zip(ks, rs)):
                    self.assertNotEqual(N % l, 0)
                    continue
                loc = sum(k*y*pow(x, -1, l) for k, y, (_, x) in zip(ks, C, parts))
                self.assertEqual(N % l == 0, loc % l == 0)
                for w in (5, 7, 13, 16, 25, 26):
                    if gcd(w, D) != 1:
                        continue
                    for z, b in product(range(1, w), {0, 1 % l, l-1}):
                        real = Fraction(37, 13)
                        lhs = Fraction(b*loc, l)+Fraction(z*N*pow(D, -1, w), w)
                        rhs = Fraction(0)
                        for (c, x), r, k, y in zip(parts, rs, ks, C):
                            u = r*(l*z*pow(c, -1, w)+w*b*y)
                            self.assertNotEqual(u % w, 0)
                            t = k//r
                            lhs += real*k/(c*x)
                            rhs += Fraction(u*t*pow(x, -1, w*l), w*l)+real*r*t/(c*x)
                        self.assertEqual((lhs-rhs).denominator, 1)

    def test_shifted_product(self):
        for m, A, b in [(12, 5, 4), (35, 18, 7), (17, 8, 16)]:
            for gamma in (Fraction(-1, m), Fraction(57, 9), Fraction(-2001, 2)):
                for x in range(A+1, 2*A+1):
                    if gcd(x, m) > 1:
                        continue
                    s = b*pow(x, -1, m)
                    s -= m*round(Fraction(s, m)+gamma/x)
                    delta = abs(s+gamma*m/x)
                    self.assertLessEqual(2*delta, m)
                    self.assertEqual(x*s % m, b)
                    self.assertLessEqual(abs(x*s+gamma*m), 2*A*delta)
                    size = abs(sum(exp(2j*pi*float(t*(Fraction(s, m)+gamma/x)))
                                   for t in range(5, 10)))
                    self.assertLessEqual(size*float(delta), m/2+1e-8)

    def test_full_inversion(self):
        # The weight depends on g. Include powers far beyond the
        # multiplicity in D, and test the sum before taking absolute values.
        for D in (6, 12, 35, 40, 77):
            for N in [*range(1, 200), 2**11*3**4*13, 5**6*7**2*11]:
                G, u = supported_part(N, D)
                pieces = {}
                for l in divisors(N):
                    if any(D % p for p in set(factors(l))):
                        continue
                    for b in divisors(l):
                        ps = factors(b)
                        if len(set(ps)) != len(ps):
                            continue
                        g = l//b
                        pieces[g] = pieces.get(g, 0) + (-1)**len(ps)
                self.assertEqual({g: v for g, v in pieces.items() if v}, {G: 1})
                for w in (3, 5, 11):
                    if gcd(w, D) == 1:
                        self.assertEqual(sum(v*Fraction(N, N+g*w)
                                             for g, v in pieces.items()),
                                         Fraction(u, u+w))

    def test_fourth_after_switch(self):
        # Fixed local character modulo l, w-dependent real shift and
        # denominator weights. Include z=0 only for the fourth moment.
        l, r, D, c, v = 6, 2, 4, 3, 5
        for w in (5, 7, 11, 25):
            pairs = [(x, t) for x in range(7, 16) if gcd(x, w*l) == 1
                     for t in (1, 2)]
            def weight(x, t):
                angle = v*r*c*t*pow(x, -1, l)/l + 43*t/(w*x) + x/13
                return exp(2j*pi*angle)/(t+1)
            energy = 0.
            for z in range(w):
                s = sum(weight(x, t)*exp(2j*pi*((z*r*t*pow(D*x, -1, w)) % w)/w)
                        for x, t in pairs)
                energy += abs(s)**4/w
            mass = [0j]*w
            for (x, t), (y, u) in product(pairs, repeat=2):
                b = (t*pow(x, -1, w)+u*pow(y, -1, w)) % w
                mass[b] += weight(x, t)*weight(y, u)
            self.assertAlmostEqual(energy, sum(abs(m)**2 for m in mass), places=9)

    def test_archive(self):
        rows = read("local_densities")
        self.assertEqual(len(rows), 16)
        for row, expected in zip(rows, archive()):
            self.assertEqual(list(row.values())[:-1], list(map(str, expected[:-1])))
            self.assertAlmostEqual(float(row["p_weight"]), float(expected[-1]))
