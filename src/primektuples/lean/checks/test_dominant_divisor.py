"""Exact divisor choices and inverse progressions in DOMINANT_DIVISOR.md."""
from cmath import exp, pi
from math import gcd
import unittest

from test_quarter_factors import divisors, mobius_power, powers


def choices(n, q, t):
    return [b for b in divisors(n) if b < n//b and (n//b > q or b <= t)]


def corrected(n, q, t):
    return mobius_power(n, 1)+sum(mobius_power(b, 2) for b in choices(n, q, t))


class DominantTests(unittest.TestCase):
    def test_choice(self):
        overlap = corrected_count = 0
        for n in range(2, 1400):
            p = max(powers(n))
            s = n//p
            for q in (0, 3, 10, 52, p-1, p):
                for t in (0, 1, 2, s-1, s):
                    short = set(choices(n, q, t))
                    first = {b for b in divisors(n) if n//b > max(q, b)}
                    second = {b for b in divisors(n) if b < n//b <= q and b <= t}
                    self.assertFalse(first & second)
                    self.assertEqual(short, first | second)
                    if s < p and (p > q or s <= t):
                        self.assertEqual(short, set(divisors(s)))
                        self.assertEqual(corrected(n, q, t), 0)
                        corrected_count += 1
                        overlap += int(p > q and s <= t)
        self.assertGreater(min(overlap, corrected_count-overlap), 0)

    def test_inverse_rectangle(self):
        # The class may be a nonunit on the extra modulus z.
        for e, z in ((1, 2), (3, 4), (5, 6), (9, 5), (11, 1)):
            q = z*e
            for t in range(q):
                if gcd(t, e) != 1:
                    continue
                a = range(11, 11+3*q+5)
                c = [l for l in range(5, 5+2*q+7) if gcd(l, q) == 1]
                exact = sum((x*y-t) % q == 0 for x in a for y in c)
                total = len(a)*len(c)
                for j in range(1, q):
                    total += (sum(exp(-2j*pi*j*x/q) for x in a)
                              * sum(exp(2j*pi*(j*t*pow(y, -1, q) % q)/q) for y in c))
                self.assertAlmostEqual(abs(total/q-exact), 0., places=9)

    def test_switched_order_and_progression(self):
        # Keep the sign of the fixed difference in both orientations.
        seen = set()
        for n in range(81, 480):
            for h in (-2, 2):
                for e in divisors(n):
                    if e*e <= n:
                        continue
                    y = n//e
                    if y <= 2 or n % 2 == 0:
                        continue
                    for a in divisors(n+h):
                        d = (n+h)//a
                        self.assertNotEqual(a, y)
                        self.assertEqual(e < d, a < y)
                        if e >= d:
                            continue
                        for b in divisors(d):
                            if (d//b)**2 <= 4*n:
                                continue
                            self.assertEqual(gcd(n, a*b), 1)
                            self.assertEqual((e*y+h) % (a*b), 0)
                            self.assertLess(4*n*(a*b)**2, (n+h)**2)
                            seen.add((h, b > 1))
        self.assertEqual(len(seen), 4)

    def test_pair_coverage(self):
        # m = sqrt(X). Use integer comparisons even right at m = q^9.
        hits = set()
        for q in range(2, 6):
            for m in (q**9, q**9+1, 2*q**9):
                for e in (m-1, m, m+1, q*m-1, q*m, q*m+1, m*m):
                    for d in (e, e+1, q*min(e, m), q*min(e, m)+1):
                        if d < e:
                            continue
                        first = d > q*min(e, m)
                        second = e**3*q**6 <= m**4
                        self.assertTrue(first or second)
                        hits.add((first, second))
        self.assertEqual(len(hits), 3)

    def test_symmetric_correction(self):
        # t^2 < lower < w and d <= w^2. The larger argument is
        # deliberately not distinguished in this calculation.
        for t, lower, w in ((3, 10, 29), (5, 28, 73), (7, 51, 101)):
            seen = set()
            for d in range(lower+1, w*w+1):
                ps = powers(d)
                if max(ps.values()) > 1:
                    continue
                chosen = set(choices(d, w, t))
                if d <= t*w:
                    self.assertEqual(chosen, {b for b in divisors(d) if b <= t})
                else:
                    self.assertEqual(chosen, {b for b in divisors(d) if d//b > w})
                k = corrected(d, w, t)
                self.assertEqual(k % 2, 0)
                if k:
                    self.assertLessEqual(max(ps), w)
                    self.assertGreater(d//max(ps), t)
                    seen.add(d > t*w)
                if len(ps) == 2:
                    self.assertEqual(k, 2*int(min(ps) > t and max(ps) <= w))
            self.assertEqual(len(seen), 2)

    def test_switched_cofactor_coefficients(self):
        # Compare coefficients of each formal log(a) separately.
        t, w = 3, 37
        for m in range(240, w*w):
            lower = m//w
            direct = {a: corrected(m//a, w, t)-mobius_power(m//a, 1)
                      for a in divisors(m) if m//a > max(lower, t*t)}
            for a, total in direct.items():
                d = m//a
                small = sum(mobius_power(b, 2) for b in divisors(d)
                            if b <= t and d <= t*w)
                switched = sum(mobius_power(b, 2) for b in range(1, (m-1)//(a*w)+1)
                               if m % (a*b) == 0 and a*t*w < m)
                self.assertEqual(total, small+switched)

    def test_medium_blocks(self):
        # Work in the quotient of Dirichlet convolution through w^2-1.
        # Use full integers, including repeated prime factors.
        t, w = 3, 83
        bound = w*w

        def convolution(left, right):
            values = [0]*bound
            for i in range(1, bound):
                if left[i]:
                    for j in range(1, (bound-1)//i+1):
                        values[i*j] += left[i]*right[j]
            return values

        u = [0]+[mobius_power(i, 1) if i <= t else 0 for i in range(1, bound)]
        r = [0]+[int(i <= w) for i in range(1, bound)]
        v = convolution(u, r)
        v[1] -= 1
        self.assertFalse(any(v[:t+1]))
        crossing = convolution(u, u)
        crossing[:t+1] = [0]*(t+1)
        result = [-x for x in convolution(crossing, r)]
        term = convolution(u, convolution(v, v))
        j = 2
        while t**j < bound:
            result = [x+(-1)**j*y for x, y in zip(result, term)]
            term = convolution(term, v)
            j += 1
        self.assertEqual(term, [0]*bound)
        for d in range(t**3+1, bound):
            self.assertEqual(result[d], corrected(d, w, t))

    def test_two_large_primes(self):
        # Compare twice the weights as formal linear forms in prime logs.
        # The second version computes the removed term from four short factors.
        t, w, lower = 5, 151, 100
        seen = set()
        for m in range(4100, lower*w):
            ps = powers(m)
            if max(ps.values()) != 1:
                continue
            h = {p: 0 for p in ps}
            f = h.copy()
            direct = h.copy()
            for a in divisors(m):
                if m//a > lower:
                    for p in powers(a):
                        h[p] += 2*corrected(m//a, w, t)
                if a > t:
                    continue
                count = sum(x <= w and m//a//x <= w for x in divisors(m//a))
                for p in powers(a):
                    f[p] -= mobius_power(a, 2)*count
                for c in divisors(a):
                    for p in powers(c):
                        direct[p] += 2*mobius_power(a//c, 3)*count
            self.assertEqual(direct, f)
            p, q = (sorted(ps, reverse=True)+[1])[:2]
            if p > w or m//(p*q) <= t:
                self.assertEqual(h, f)
                seen.add((p > w, any(f.values())))
            elif h != f:
                seen.add("survivor")
        self.assertIn((True, False), seen)
        self.assertIn((False, True), seen)
        self.assertIn("survivor", seen)

    def test_integer_transfer(self):
        # A finite check of the short formula and the signed free-factor
        # expansion with the exact moving complementary cutoff.
        coverage = set()
        for w, t, low, high in ((109, 3, 1100, 6200), (131, 5, 3350, 9500),
                                (181, 7, 8890, 12000)):
            for m in range(low, high):
                ps = sorted(powers(m), reverse=True)
                if max(powers(m).values()) != 1:
                    continue
                p, q = (ps+[1])[:2]
                ds = divisors(m)
                small = sum(mobius_power(i, 1) for i in ds if i*w < m)
                pairs = sum(mobius_power(s, 2)
                            for s in ds if s <= t for x in divisors(m//s)
                            if x <= w and m//s//x <= w)
                self.assertEqual(pairs % 2, 0)
                value = int(len(ps) == 1)-small+pairs//2
                self.assertEqual(value % 2, 0)
                if p > w or m//(p*q) <= t:
                    self.assertEqual(value, 0)
                    coverage.add("zero")
                elif len(ps) == 3:
                    self.assertEqual(value, 2)
                    coverage.add("triple")
                if min(ps) > t and len(ps) >= 2:
                    even = sum(i*w < m and mobius_power(i, 1) == 1 for i in ds)
                    self.assertEqual(value, 2**(len(ps)-1)-2*even)
                # Compare coefficients of each log p in the moving formula.
                for prime in ps:
                    total = sum(corrected(m//a, w, t) for a in ds
                                if a <= w and a % prime == 0)
                    removed = sum(-mobius_power(s, 2)
                                  for s in ds if s <= t and s % prime == 0
                                  for x in divisors(m//s) if x <= w and m//s//x <= w)
                    self.assertEqual(2*total-removed, 2*value)
        self.assertEqual(coverage, {"zero", "triple"})

    def test_exact_small_parts(self):
        # Split d, or (s,x,y), between the prescribed small part
        # and a complementary rough member, including strict endpoints.
        w, t, cutoff = 61, 11, 5
        for n in range(510, 3001):
            if max(powers(n).values()) > 1:
                continue
            small = max(i for i in divisors(n) if all(p <= cutoff for p in powers(i)))
            m = n//small
            direct = sum(mobius_power(i, 1) for i in divisors(n) if i*w < n)
            split = sum(mobius_power(a0, 1)*mobius_power(b, 1)
                        for a0 in divisors(small) for b in divisors(m) if a0*b*w < n)
            self.assertEqual(direct, split)
            direct = sum(mobius_power(s, 2)
                         for s in divisors(n) if s <= t for x in divisors(n//s)
                         if x <= w and n//s//x <= w)
            split = 0
            for s0 in divisors(small):
                for x0 in divisors(small//s0):
                    y0 = small//s0//x0
                    for b in divisors(m):
                        if s0*b > t:
                            continue
                        for c in divisors(m//b):
                            if x0*c <= w and b*c*small*w >= n*y0:
                                split += mobius_power(s0, 2)*mobius_power(b, 2)
            self.assertEqual(direct, split)

    def test_residual_marker_roots(self):
        # A prime already in one small part may appear again on
        # the same member after relaxing squarefreeness.
        for h in (2, 6, 10):
            for t1, t2 in ((1, 1), (3, 5), (5, 7), (7, 3), (11, 1)):
                if gcd(t1*t2, h) > 1:
                    continue
                n0 = next(n for n in range(t1*t2) if n % t1 == (n+h) % t2 == 0)
                for p in (2, 3, 5, 7, 11):
                    roots = {j for j in range(p)
                             if (n0//t1+t2*j)*((n0+h)//t2+t1*j) % p == 0}
                    self.assertEqual(len(roots), 1 if h*t1*t2 % p == 0 else 2)
                    for j in range(2*p):
                        n = n0+j*t1*t2
                        self.assertEqual(j % p in roots, n//t1*((n+h)//t2) % p == 0)

    def test_two_markers(self):
        # c=u*q and a multiple of v. The markers may share primes.
        seen = set()
        for h in (-2, 2):
            for m in range(101, 2401, 2):
                for b in (1, 7):
                    for u in (1, 3, 5, 15):
                        for v in (1, 3, 5, 15):
                            r = b*u*v
                            for q in (1, 3, 7, 11, 25):
                                d = b*u*q
                                expected = m % d == 0 and (m//d) % v == 0
                                self.assertEqual(expected, (m+h) % (r*q) == h % (r*q))
                                if expected:
                                    seen.add((gcd(u, v) > 1, gcd(q, r) > 1))
        self.assertEqual(len(seen), 4)

    def test_switched_interval(self):
        # Fixed other positions, also checking full and omitted product cutoffs.
        for n in range(81, 261):
            for d in divisors(n):
                for e in divisors(n+2):
                    for g in divisors(n+6):
                        if d <= max(e, g):
                            continue
                        for r in (3, 5):
                            cond = min(e*g, d*g, d*e) > r and d*e*g > r*r
                            self.assertEqual(cond, e*g > r and e*g*d > r*r)
                            if not cond:
                                continue
                            for b in divisors(d):
                                c = d//b
                                if b < c and c > 2*e*g:
                                    a = n//d
                                    self.assertLess(a*b*2*e*g, n)
                                    self.assertGreater(d, e*g)


if __name__ == "__main__":
    unittest.main()
