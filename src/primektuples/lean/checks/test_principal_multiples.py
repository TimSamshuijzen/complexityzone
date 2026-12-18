"""Finite arithmetic checks for PRINCIPAL_MULTIPLES.md."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import gcd, prod

from test_cross_moduli import mu, phi, ram
from test_gauss_pair import close, root
from test_relative_phase import divisors


def triple_range():
    eps = Q(1, 100000)
    corners = list(product(*[map(Q, interval) for interval in (
        ('.201', '.202'), ('.203', '.204'), ('.1929', '.2'))]))
    for a, b, j in corners:
        m = a+b
        k = 1-m-j
        assert min(k, j, m) > eps
        d = Q('.585')
        assert d+eps < k+j and d+k < 1-2*eps
        assert k+j+d/7 < Q(153, 224)-10*eps
        assert k+4*j+d < Q(57, 32)-10*eps
    assert min(Q(57, 32)-(1-a-b+3*j) for a, b, j in corners) == Q('.58525')
    print(f'Triple-convolution inequalities verified at all {len(corners)} corners.')


def multiples():
    # Keep both the singleton s and prime s, repeated products, odd and
    # even d, nonunits on both sides, and a complex oscillatory weight.
    left = [prod(row) for row in product((7, 11), (13, 17), (5, 7),
                                         (1, 3), (11, 19))]
    right = [prod(row) for row in product((17, 19), (23, 29),
                                          (31, 37), (41, 43))]
    bottom, top, cutoff = 29, 144, 10
    moduli = range(bottom, top+1)
    large = range(cutoff+1, top+1, 2)
    assert top//min(large) < 17
    units = {d: [a for a in range(d) if gcd(a, d) == 1] for d in range(1, top+1)}

    @lru_cache(None)
    def additive(d, n):
        value = sum(root(d, a*n) for a in units[d])
        close(value, ram(d, n))
        return value

    def w(d):
        return root(47, d*d+3*d)/(1+d/50)

    count = shared = nonunits = 0
    for freq in (0, 1, -7):
        def phase(n):
            return root(100003, freq*n)

        def discrepancy(h):
            return (sum(phase(n) for n in left if (n+2) % h == 0)
                    - sum(phase(n) for n in left if gcd(n, h) == 1)/phi(h))

        @lru_cache(None)
        def response(d):
            return sum(phase(t)*additive(d, t) for t in right)

        by_modulus = 0j
        for d in moduli:
            shifted = sum(phase(n)*additive(d, n+2) for n in left)
            centered = 0j
            for h in divisors(d):
                if h % 2 == 0:
                    continue
                mean = sum(phase(n) for n in left if gcd(n, h) == 1)/phi(h)
                centered += mu(d//h)*h*(mean + discrepancy(h))
                shifted -= mu(d//h)*h*(mean + (discrepancy(h) if h <= cutoff else 0))
            close(centered, sum(phase(n)*additive(d, n+2) for n in left))
            by_modulus += w(d)*response(d).conjugate()*shifted/phi(d)

        by_divisor = 0j
        for h in large:
            original = 0j
            reduced = 0j
            for v in range(1, top//h+1):
                d = h*v
                if d < bottom:
                    continue
                original += h*mu(v)*w(d)*response(d).conjugate()/phi(d)
                if gcd(h, v) > 1:
                    close(response(d), 0)
                    shared += 1
                else:
                    close(response(d), mu(v)*response(h))
                    if mu(v):
                        reduced += w(d)/phi(v)
                nonunits += any(gcd(h, t) > 1 for t in right)
                count += 1
            reduced *= h*response(h).conjugate()/phi(h)
            close(original, reduced)
            by_divisor += reduced*discrepancy(h)
        close(by_divisor, by_modulus)
    assert shared and nonunits
    print(f'{count} weighted multiples verified, including {shared} shared-prime '
          f'cases and {nonunits} with a nonunit product.')


def simultaneous():
    # Two independent product boxes with different fourth intervals.
    cells = [((7,), (11,), (17, 19), (23, 29)),
             ((7,), (13,), (17, 19), (23,))]
    sample = [prod(row) for cell in cells for row in product(*cell)]
    assert len(sample) == len(set(sample)) and max(sample) < 2*min(sample)
    interval = range(min(sample), max(sample)+1)
    weights = {t: (t*t+2*t) % 23 - 9 for t in interval}

    def marginal(d):
        return sum(weights[t] for t in range(min(interval)+(-min(interval) % d),
                                             interval.stop, d))

    for partner in (1, 2, 3):
        left = [0, partner]
        right = [i for i in range(4) if i not in left]
        hits = dict.fromkeys(interval, 0)
        centered = extra = Q()
        for cell in cells:
            def group(indices):
                return [prod(pair) for pair in product(*(cell[i] for i in indices))]

            u, v = group(left), group(right)
            a, b = (sum(Q(1, d) for d in group_) for group_ in (u, v))
            extra += (a*b*marginal(1) - a*sum(map(marginal, v))
                      - b*sum(map(marginal, u)))
            # Compute the centered sum separately with integer numerators.
            num = 0
            for t in interval:
                x = sum(t % d == 0 for d in u)
                y = sum(t % d == 0 for d in v)
                hits[t] += x*y
                num += (weights[t]*(x*a.denominator-a.numerator)
                        * (y*b.denominator-b.numerator))
            centered += Q(num, a.denominator*b.denominator)
        assert all(hits[t] == int(t in sample) for t in interval)
        assert centered == sum(weights[t] for t in sample) + extra
    print(f'Exact simultaneous hits and centering verified for all three '
          f'pairings on {len(interval)} integers.')


if __name__ == '__main__':
    triple_range()
    multiples()
    simultaneous()
