"""Independent finite tests for NEIGHBOR_CORRELATIONS.md."""
from cmath import exp
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product, combinations
from math import gcd, lcm, pi, prod


@lru_cache(None)
def divisors(n):
    return [d for d in range(1, n+1) if n % d == 0]


@lru_cache(None)
def mu(n):
    return 1 if n == 1 else -sum(mu(v) for v in divisors(n) if v < n)


@lru_cache(None)
def phi(d):
    return sum(gcd(i, d) == 1 for i in range(d))


def b(q, n):
    return Q(q, phi(q)) if gcd(q, n) == 1 else Q(0)


def ram(v, n):
    return sum(d*mu(v//d) for d in divisors(gcd(v, n)))


def phase(a, q):
    return exp(2j*pi*(a % q)/q)


def densities():
    for w, d in product((1, 2, 6, 30), range(1, 25)):
        for n in range(-4, 67):
            rhs = b(w, n)*sum(Q(mu(v)*ram(v, n), phi(v))
                              for v in divisors(d) if gcd(v, w) == 1)
            assert b(w*d, n) == rhs
    # Terms outside the conditional expectation modulo W*v vanish.
    w, limit = 6, 8
    periods = [v for v in range(1, limit+1) if gcd(v, w) == 1 and mu(v)]
    size = lcm(w, *periods)
    model = [b(w, n)*sum(Q(mu(v)*ram(v, n), phi(v)) for v in periods)
             for n in range(size)]
    for v in periods:
        for i in range(w*v):
            row = model[i::w*v]
            assert sum(row) == len(row)*b(w*v, i)
    print("Local density identities and projections checked.")


def local_frequencies():
    # The full period makes the off-diagonal terms of (7) vanish exactly.
    for w, limit, d, a in ((2, 5, 3, 1), (6, 8, 8, 3), (6, 8, 5, 1)):
        width = limit**2
        vs = [v for v in range(1, limit+1) if gcd(v, w) == 1 and mu(v)]
        size = lcm(w, *vs)
        coeff = [float(b(w, n)*sum(Q(mu(v)*ram(v, n), phi(v)) for v in vs
                                    if d % v)) for n in range(size)]
        alpha = Q(a, d) + Q(1, 2*d*limit)
        def twist(freq, j):
            return phase(freq.numerator*j, freq.denominator)
        observed = sum(abs(sum(coeff[(n+w*j) % size]*twist(alpha, j)
                               for j in range(width))/width)**2
                       for n in range(size))/size
        expected = 0
        for v in vs:
            if d % v:
                for u in range(v):
                    if gcd(u, v) == 1:
                        freq = alpha + Q(u*w, v)
                        expected += abs(sum(twist(freq, j) for j in range(width))
                                        /width/phi(v))**2
        assert abs(observed-expected*w/phi(w)) < 1e-10
    print("Rational frequency subtraction and residual energies checked.")


def transforms():
    for width, step in product((4, 7, 9), (2, 5)):
        size, nmax = 2*width, 33
        def g(n):
            return phase(n*n-2*n, 13) if 1 <= n <= nmax else 0j

        def f(n):
            return phase(n**3+1, 11) + (n % 3 == 0)

        def short(fn, n, j):
            return sum(fn(n+step*r)*phase(r*j, size) for r in range(width))/width

        def taper(t):
            return 1-abs(t)/width

        lags = range(1-width, width)
        z, energy = [], 0
        e = {t: sum(g(n).conjugate()*f(n+t*step)
                    for n in range(1, nmax+1))/nmax for t in lags}
        for j in range(size):
            acc = 0j
            for n in range(-width*step, nmax+1):
                val = short(g, n, j)
                energy += abs(val)**2/nmax
                acc += val.conjugate()*short(f, n, j)
            z.append(width*acc/(size*nmax))
            assert abs(z[j]-sum(taper(t)*e[t]*phase(t*j, size)
                                for t in lags)/size) < 1e-10
        assert abs(energy-size/width) < 1e-10
        for t in lags:
            assert abs(taper(t)*e[t]-sum(v*phase(-j*t, size)
                                         for j, v in enumerate(z))) < 1e-10
        assert abs(sum(abs(v)**2 for v in z)*size
                   -sum(abs(taper(t)*e[t])**2 for t in lags)) < 1e-10
        length = width//2
        y = [(1-sum(phase(-j*t, size)/taper(t)
                    for t in range(1, length+1))/length)*v for j, v in enumerate(z)]
        assert abs(sum(y)-e[0]+sum(e[t] for t in range(1, length+1))/length) < 1e-10
        # A cyclic band with three partners per row and per column.
        pairs = sum(abs(v*y[(j+s) % size]) for j, v in enumerate(y)
                    for s in (-1, 0, 1))
        assert pairs <= 3*sum(abs(v)**2 for v in y) + 1e-10
    print("Signed lags, triangular weights, inverse transform and sparse pairs checked.")


def changes():
    # Cyclic indices remove the endpoint error in the first differences.
    n, w, h = 97, 6, 2
    f = [Q(7*(j % 11)-27, 11) for j in range(n)]
    def corr(t):
        return sum(f[j]*f[(j+h+w*t) % n] for j in range(n))/n
    for t in range(1, 21):
        diff = [f[j]-f[(j+w*t) % n] for j in range(n)]
        assert sum(diff[j]*diff[(j+h) % n] for j in range(n))/(2*n) == (
            corr(0)-(corr(t)+corr(-t))/2)
    assert 3-Q(8, 2) == -1 and 2-Q(8, 2) == -2
    print("Symmetric centered changes and pair exponents checked.")


def odd_rows():
    for k in range(2, 7):
        rows = [r for r in product((0, 1), repeat=k) if sum(r) % 2 == 1]
        assert len(rows) == 2**(k-1) and (0,)*k not in rows
        for j in range(k):
            for chosen in combinations(range(k), j):
                assert sum(not any(r[i] for i in chosen)
                           for r in rows) == 2**(k-1-j)
    # Multiply the exact probabilities by row, including boundary rows.
    for pattern in ((0, 2), (0, 2, 6), (0, 2, 6, 8)):
        k = len(pattern)
        rows = [r for r in product((0, 1), repeat=k) if sum(r) % 2 == 1]
        for j in range(1, k+1):
            for sites in combinations(range(12), j):
                anchors = {x-h for x in sites for h in pattern}
                forbidden = any(all(m+h in sites for h in pattern) for m in anchors)
                probability = prod(Q(sum(all(not bit for bit, h in zip(r, pattern)
                                               if m+h in sites) for r in rows), len(rows))
                                   for m in anchors)
                assert probability == (0 if forbidden else Q(1, 2**(k*j)))
    print("All proper bit projections and the translated exclusion rule checked.")


if __name__ == "__main__":
    densities()
    local_frequencies()
    transforms()
    changes()
    odd_rows()
