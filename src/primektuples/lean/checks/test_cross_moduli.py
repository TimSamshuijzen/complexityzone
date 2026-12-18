"""Arithmetic checks for CROSS_MODULI.md. Run from the checks directory."""
from fractions import Fraction as Q
from itertools import product
from math import gcd, prod

from test_gauss_pair import close, root
from test_relative_phase import divisors


def phi(n):
    return sum(gcd(a, n) == 1 for a in range(n))


def mu(n):
    primes = [p for p in divisors(n) if len(divisors(p)) == 2]
    return (-1)**len(primes) if prod(primes) == n else 0


def ram(d, n):
    return sum(mu(d//l)*l for l in divisors(gcd(d, n)))


def projections():
    left = [prod(r) for r in product((3, 5), (7, 11), (13, 17), (1, 19), (3, 23))]
    right = [prod(r) for r in product((5, 7), (11, 13), (17, 19), (23, 29))]
    for d in range(1, 71):
        units = [a for a in range(d) if gcd(a, d) == 1]
        comparison = sum(Q(mu(d//l)*l, phi(l)) for l in divisors(d) if l % 2)
        assert abs(comparison) == Q(mu(d)**2, phi(d))

        def signal(rows):
            return {a: sum(root(d, a*n)*root(100003, n) for n in rows) for a in units}

        def reduced(rows, shift):
            return sum(root(100003, n)*ram(d, n-shift) for n in rows)

        f, t = signal(left), signal(right)
        fx, ty = sum(f.values())/len(units), sum(t.values())/len(units)
        close(sum(root(d, 2*a)*fx*t[a].conjugate() for a in units),
              reduced(left, 0)*reduced(right, 2).conjugate()/phi(d))
        close(sum(root(d, 2*a)*f[a]*ty.conjugate() for a in units),
              reduced(left, -2)*reduced(right, 0).conjugate()/phi(d))
    print('Both principal projections and coprime comparisons verified through modulus 70.')


def dispersion():
    # A finite analogue of (8), using every frequency modulo l.
    # All n exceed the differences |h|, and are prime.
    values = {31: 1, 37: 2, 41: -1, 43: 3, 47: 1, 53: 2, 59: -2, 61: 1}
    weights = {m: (m*m+2) % 7 for m in range(3, 23)}
    count = 0
    for a in (-2, 2):
        for l in range(3, 24, 2):
            u = [x for x in range(l) if gcd(x, l) == 1]
            b = {r: sum(y for n, y in values.items() if n % l == r) for r in u}
            mean = Q(sum(b.values()), len(u))
            direct = sum(w*(b[a*pow(m, -1, l) % l]-mean)**2
                         for m, w in weights.items() if gcd(m, l) == 1)
            freq = [sum(w*root(l, -j*m) for m, w in weights.items())/l for j in range(l)]
            transformed = 0j
            for j, c in enumerate(freq):
                pure = mean**2*ram(l, j)
                linear = sum(2*mean*b[r]*root(l, a*j*pow(r, -1, l)) for r in u)
                quad = 0j
                for n, t in product(values, repeat=2):
                    if (t-n) % l:
                        continue
                    if t == n:
                        phase = root(l, a*j*pow(n, -1, l))
                    else:
                        h = (t-n)//l
                        assert (t-n-h) % (2*abs(h)) == 0
                        assert gcd(h, n) == gcd(n, t) == 1
                        # Equality modulo 1 with the small phase included.
                        diff = Q(pow(n, -1, l), l)+Q(h*pow(t, -1, n), n)-Q(1, n*l)
                        assert diff.denominator == 1
                        phase = root(n, -a*j*h*pow(t, -1, n))*root(n*l, a*j)
                        count += 1
                    quad += values[n]*values[t]*phase
                transformed += c*(quad-linear+pure)
                if j == 0:
                    close(quad-linear+pure, sum((v-mean)**2 for v in b.values()))
            close(transformed, direct)
    print(f'Dispersion, zero frequency and {count} ordered reciprocal phases verified.')


def ranges():
    for m in map(Q, ('.465', '.5')):
        for k in map(Q, ('.001', '.072')):
            assert 2*k+Q('.5')-m < Q('.1929')
        assert (Q('.5')-m)/2-Q('.203') <= -Q('.185')
    assert Q('.5')-Q('.037') > 2*Q('.206')
    for delta in map(Q, ('0', '.001', '.02', '.021')):
        assert 2*delta-(Q('.5')+delta)/12 <= -Q(17, 12000)
        assert 3*delta/2-(Q('.5')+delta)/12 <= -Q(143, 12000)
        assert 2*delta < Q(11, 150)
    assert Q(17, 12000) > Q('.0001')
    # For every corner of the prime box the admissible intervals in s
    # cover the full stated interval, including the near-balanced gap.
    for a, b, e in product(map(Q, ('.201', '.202')), map(Q, ('.203', '.204')),
                            map(Q, ('.1929', '.2'))):
        intervals = sorted((Q(lo)-t, Q(hi)-t) for t in (a+b, a+e)
                           for lo, hi in (('.479', '.499'), ('.501', '.521')))
        top = Q('.075')
        for lo, hi in intervals:
            if lo <= top:
                top = max(top, hi)
        assert top >= Q('.119')
    for d in (60, 120, 420):
        for k in divisors(d):
            for v in divisors(d):
                assert (d//v) % (k//gcd(k, v)) == 0
                assert Q(gcd(k, v), v**4) <= Q(1, v**3)
    print('Conductor, frequency, dyadic endpoint and grouping inequalities verified.')


if __name__ == '__main__':
    projections()
    dispersion()
    ranges()
