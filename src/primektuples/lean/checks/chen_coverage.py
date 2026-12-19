"""Finite checks for chen/COVERAGE.md with exact integer endpoints."""

from bisect import bisect_right
from math import gcd, isqrt, prod
from sys import argv

from pair_results import factors, root, table


def check(x):
    least = table(x)
    primes = [p for p in range(2, x + 1) if least[p] == p]
    regular_unmarked, twins, separated = set(), set(), set()
    for p in primes:
        n = p + 2
        if n > x:
            break
        f = factors(n, least)
        if len(f) == 1 or (len(f) == 2 and f[0] < f[1] and
                           n < f[0]**10 and f[0]**100 <= n**49):
            separated.add(p)
        if p == 2 or p**10 <= x**9 or len(f) != len(set(f)):
            continue
        if min(f)**3 > x:
            regular_unmarked.add(p)
            if len(f) == 1:
                twins.add(p)

    rows, edge, relaxed = set(), set(), 0
    boundary = x**9799  # 0.48995 = 9799/20000
    for q in primes[bisect_right(primes, root(x, 3)):bisect_right(primes, isqrt(x))]:
        y = x // q
        # The inverse is taken only for the small odd-prime sieve.
        m = prod(primes[1:bisect_right(primes, root(y, 5))])
        shift = -2 * pow(q, -1, m) % m
        assert gcd(shift, m) == 1 and (q * shift + 2) % m == 0
        actual = {p for p in range(q*q - 2, x - 1, q) if p in regular_unmarked}
        sifted, exact = set(), set()
        for r in primes[:bisect_right(primes, y)]:
            p = q*r - 2
            assert gcd(p, m) == gcd(r + shift, m)
            if gcd(r + shift, m) == 1:
                sifted.add(p)
            if q < r and p**10 > x**9 and least[p] == p:
                exact.add(p)
        assert actual == exact and actual <= sifted and rows.isdisjoint(actual)
        rows.update(actual)
        relaxed += len(sifted)
        if q**20000 > boundary:
            edge.update(actual)

    assert rows == regular_unmarked - twins
    assert twins <= separated
    print(x, len(regular_unmarked), len(twins), len(rows), len(edge), relaxed, len(separated))


if __name__ == "__main__":
    print("x U T B outer sifted separated")
    for scale in map(int, argv[1:] or [101**2, 59048, 59049, 59050, 100000, 1000000]):
        assert scale >= 100
        check(scale)
