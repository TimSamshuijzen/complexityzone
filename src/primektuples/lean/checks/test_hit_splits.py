"""Exact upper sums for HIT_SPLITS.md and the signed bound."""
import csv
from fractions import Fraction as Q
from itertools import chain, combinations
from math import gcd, isqrt, prod
from pathlib import Path

from test_absent_divisors import band
from test_switched_semiprimes import integral_bounds, log_bound, up


def wide(steps):
    dt = Q(1, 15*steps)
    total = 0
    for j in range(steps):
        l = Q(2, 5)+j*dt
        r = l+dt
        # The two log arguments lie in [1,2], and z(1-z) is increasing.
        total += dt*up(log_bound(4-5*l)*(1+log_bound(5*r-1))/(l*(1-l)))
    return total


def certify():
    K = Q(10, 3)
    W = wide(6000)
    _, J, four = integral_bounds(24000)
    B, U = band(Q(196, 100000))
    B3, U3 = band(Q(141, 100000), primes_only=True)
    save = K*B-U
    signed = 2*(K*J-save)
    raw = 2*(K*(J-B3)+U3)+6*log_bound(Q(3, 2))*four
    print('W, J, saving', up(W), up(J), -up(-save))
    print('One sign, hit-bearing splits', up(K*W))
    print('Both signs, all eligible splits', up(2*K*J))
    print('Both signs, signed cost', up(signed))
    print('Both signs, raw cost', up(raw))
    assert W < Q(188099, 10**6) and K*W < Q(627, 1000)
    assert J < Q(36359, 10**5) and 2*K*J < Q(2424, 1000)
    assert save > Q(755, 10**5)
    assert signed < Q(2409, 1000)
    assert raw < Q(2453, 1000)


def subsets(ps):
    return chain.from_iterable(combinations(ps, j) for j in range(len(ps)+1))


def weight(ps, level):
    """Rosser terms and the first rejected prefixes, in descending order."""
    kept = {}
    stopped = set()
    for part in subsets(ps):
        for j in range(0, len(part), 2):
            if prod(part[:j])*part[j]**3 > level:
                stopped.add(part[:j+1])
                break
        else:
            assert prod(part) <= level
            kept[prod(part)] = (-1)**len(part)
    return kept, stopped


def check_weights():
    primes = (19, 17, 13, 11, 7, 5, 3)
    phi = {prod(ps): prod(p-1 for p in ps) for ps in subsets(primes)}
    for level in (1, 26, 27, 28, 125, 2189, 2197, 43000, 950000, 10**12):
        kept, blocked = weight(primes, level)
        expected = sum(Q(sign, phi[q]) for q, sign in kept.items())
        def v(ps):
            return prod((Q(p-2, p-1) for p in ps), start=Q(1))

        assert expected == v(primes) + sum(
            v(p for p in primes if p < b[-1])/phi[prod(b)] for b in blocked)
        for ps in subsets(primes):
            d = prod(ps)
            first = sum(ps[:len(b)] == b for b in blocked)
            assert first == int(d not in kept)
            val = sum(sign for q, sign in kept.items() if d % q == 0)
            assert val >= int(d == 1)
            part = sum(Q(sign, phi[q]) for q, sign in kept.items() if d % q == 0)
            assert part*v(primes) <= expected*v(ps)
    print('Checked 128 subsets at 10 levels')


def check_splits():
    """Compare direct division, the product majorant and its signed expansion."""
    x = 10**6
    X, u = x+2, 15
    assert u**5 <= X < (u+1)**5
    with Path(__file__).with_name('wide_divisors.csv').open(newline='') as data:
        row = next(r for r in csv.DictReader(data) if int(r['x']) == x)
    ps = [p for p in range(2, isqrt(X)+1)
          if all(p % q for q in range(2, isqrt(p)+1))]

    def factors(n):
        out = []
        for p in ps:
            if p*p > n:
                break
            if n % p == 0:
                n //= p
                if p <= u or n % p == 0:
                    return []
                out.append(p)
        if n > 1:
            if n <= u:
                return []
            out.append(n)
        return out

    # Deliberately small test levels. The asymptotic distribution estimates
    # are not asserted at a numerical cutoff.
    P, R = (5, 3), (13, 11, 7)
    a, _ = weight(P, 125)
    b, _ = weight(R, 2197)
    phi = {prod(s): prod(p-1 for p in s) for s in subsets(P+R)}
    terms = {i*j: a[i]*b[j] for i in a for j in b}
    assert len(terms) == len(a)*len(b)
    mass = prod(sum(Q(sign, phi[q]) for q, sign in part.items()) for part in (a, b))
    neighbors = {-2: [], 2: []}
    for t in range(3, X+1, 2):
        fp = factors(t)
        if len(fp) < 3:
            continue
        for c, d in combinations(fp, 2):
            k = c*d
            e = t//k
            if d < e < k and X**2 < e**5 and e**15 <= X**7:
                for eps in neighbors:
                    if 2 <= t-eps <= X:
                        neighbors[eps].append((t-eps, k))

    count = live = 0
    for eps, rows in neighbors.items():
        total = covered = 0
        for m, k in rows:
            fp = factors(m)
            hits = sum(t*k > X and t*t < m for t in map(prod, subsets(fp))) if fp else 0
            count += int(bool(fp))
            live += int(hits > 0)
            covered += int(hits > 0)
            val = prod(sum(sign for q, sign in part.items() if m % q == 0) for part in (a, b))
            assert val >= int(bool(fp)) >= int(hits > 0)
            total += val
        err = 0
        for q, sign in terms.items():
            direct = sum(m % q == 0 for m, _ in rows)
            assert all(gcd(m+eps, q) == 1 for m, _ in rows)
            assert direct == sum((m+eps) % q == eps % q for m, _ in rows)
            err += sign*(direct-Q(len(rows), phi[q]))
        assert covered <= total == len(rows)*mass+err
        print('Gap', eps, 'before sieve', len(rows), 'majorant', total, 'with hits', covered)
    assert count == int(row['eligible'])
    assert count-live == int(row['absent'])
    assert factors(101**2*17) == []
    assert live == 191


def check_three_hits():
    # A single eligible split, three distinct witnesses, no slack from
    # rounding the endpoint or accidentally including a large divisor.
    X = 10**7+2
    c, d, e = 31, 241, 1171
    k = c*d
    ps = (37, 41, 73, 79)
    m = prod(ps)
    assert m+2 == k*e and 1 < c < d < e < k and k*e <= X
    assert X**2 < e**5 and e**15 <= X**7
    for p in (c, d, e, *ps):
        assert p**5 > X and all(p % a for a in range(2, isqrt(p)+1))
    hits = [a for a in range(1, isqrt(m-1)+1) if m % a == 0 and a*k > X and a**5 > X**2]
    assert hits == [1517, 2701, 2923]
    print('One split at x = 10^7, witnesses', hits)


if __name__ == '__main__':
    check_weights()
    check_splits()
    check_three_hits()
    certify()
