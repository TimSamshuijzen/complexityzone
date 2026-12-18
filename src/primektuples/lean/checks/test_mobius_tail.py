"""Exact finite checks for MOBIUS_TAIL.md."""
from fractions import Fraction as Q
from itertools import combinations
from math import comb, factorial, gcd, lcm, prod


def log_upper(x):
    t = (x-1)/(x+1)
    assert 0 < t < 1
    return (2*sum(t**j/j for j in range(1, 60, 2)) +
            2*t**61/(61*(1-t*t)))


def constants():
    z, c, beta = Q(185, 1000), Q(37, 100), Q(1, 500)
    assert log_upper(1/z) < Q("1.688")
    assert beta*(1+2*z)+2*z+c*Q("1.688")-1 < Q("-.002")
    assert 2*beta+4*z+c*Q("1.688")-2 < Q("-.002")
    assert log_upper(Q(2)) < Q(".7")
    # Second moments for the prime bands above exp(sqrt(log X)).
    h = Q(7, 10)
    k = 20
    first = h**(k+1)*Q(25, 16)**k/factorial(k+1)
    assert h*25/(k+2) < Q(4, 5)
    assert 5*first < Q(42, 10**20)
    assert h*Q(25, 16)/(k+2) < Q(1, 20)
    # This upper bound also covers the single next binomial term.
    total = 5*first*Q(20, 19)/Q(".4")
    assert 3*total < Q(1, 10**17)
    assert Q(44, 221) < Q(1, 5)
    assert Q(44, 221)*2 < Q(1, 2)
    assert Q("2.2932")**2*Q(81, 5)*221/10**17 < Q(1, 10**12)
    assert Q(".570499")+Q(1, 10**6) == Q(".5705")
    for t in range(1, 25):
        assert comb(k+t, k) <= Q(5, 4)**(k+t)*4**t


def refined_enclosure():
    from test_joint_counts import joint_upper, SCALE

    upper = joint_upper(160000)
    assert upper < Q("3.5411")
    # Outward left sums for h_2(6) and h_3(6). Stream h_2 on [1,6].
    n = 500000
    h2 = h3 = 0
    for i in range(2*n, 6*n):
        if i < 5*n:
            h3 += h2//(i+1)
        h2 += SCALE//(i-n+1)
    assert Q(h2+h3, SCALE) > Q("2.29311")
    assert upper - Q(h2+h3, SCALE) < Q("1.24799")


def divisors_and_signs(x):
    factors = [[] for _ in range(x+1)]
    for p in range(2, x+1):
        if not factors[p]:
            for n in range(p, x+1, p):
                factors[n].append(p)
    for n in range(2, x+1):
        mu = {1: 1}
        for p in factors[n]:
            mu.update({p*d: -s for d, s in mu.items()})
        yield n, factors[n], mu


def cutoffs():
    seen = set()
    for n, ps, mu in divisors_and_signs(30000):
        for a, b in ((5, 12), (16, 23), (38, 51), (75, 100)):
            small = sum(v for d, v in mu.items() if d <= a)
            big = sum(v for d, v in mu.items() if d <= b)
            band = [v for d, v in mu.items() if a < d <= b]
            assert big-small == sum(band)
            assert max(0, -big*small)*4 <= len(band)**2
            if big*small < 0:
                assert max(band.count(1), band.count(-1)) >= 2
                seen.add("double jump")
            if n > b and len(ps) == 1 and ps[0] == n:
                assert big == small == 1
            if band:
                ds = [d for d in mu if a < d <= b]
                for d in ds:
                    for e in ds:
                        g = gcd(d, e)
                        u, v = d//g, e//g
                        assert gcd(u, v) == 1
                        assert lcm(d, e) == g*u*v and a*u < b*v
    assert "double jump" in seen


def f(x):
    return 20*max(0, Q(6, 25)-x) - 19*max(0, Q(1, 5)-x)


def root_weight():
    # Coordinates are integer hundredths of log X for the distinct primes.
    for i in range(101):
        w = f(Q(i, 100))
        assert 0 <= w <= 1
        if i <= 20:
            assert w == 1-Q(i, 100)
        if i >= 24:
            assert w == 0
    for k in range(2, 6):
        for xs in combinations(range(1, 16), k):
            value = sum((-1)**j*f(Q(sum(ys), 100))
                        for j in range(k+1) for ys in combinations(xs, j))
            if sum(xs) <= 20:
                assert value == 0
    assert 20**2*Q(6, 25)-(2*20*19-19**2)*Q(1, 5) == Q(81, 5)


def sieve_products():
    for k in range(0, 14, 2):
        for n in range(45):
            u = sum((-1)**i*comb(n, i) for i in range(k+1))
            i = int(n == 0)
            assert u == (comb(n-1, k) if n else 1)
            assert u-comb(n, k+1) <= i <= u
            assert (u-i)**2 <= u**2-i
    # Finite Euler factors for the square of a divisor sum with arbitrary weights.
    primes = (3, 5, 7, 11)
    ds = [prod(r) for j in range(5) for r in combinations(primes, j)]
    g = {d: prod(Q(1, p-1) for p in primes if d % p == 0) for d in ds}
    for cutoff in (10, 30, 200):
        weights = {d: Q((d % 7)-3, 5) for d in ds if d <= cutoff}
        direct = sum(wa*wb*g[lcm(a, b)] for a, wa in weights.items()
                     for b, wb in weights.items())
        diag = sum(prod(1/g[p]-1 for p in primes if r % p == 0)
                   * sum(w*g[d] for d, w in weights.items() if d % r == 0)**2
                   for r in ds)
        assert direct == diag


if __name__ == "__main__":
    constants()
    refined_enclosure()
    cutoffs()
    root_weight()
    sieve_products()
    print("Signed tail checks passed")
