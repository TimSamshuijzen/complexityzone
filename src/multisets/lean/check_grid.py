"""Exact finite counts for the full multiset grid. Python 3.9+, no dependencies."""

from functools import lru_cache
from itertools import combinations, combinations_with_replacement
from math import comb, gcd, isqrt, prod


def direct(primes):
    # Enumerate whole cells and all pairs only in small rows.
    r = len(primes)

    def cell(k):
        return {primes[-1] * prod(m) for m in combinations_with_replacement(primes, k - 1)}

    entries = cell(r)
    previous = cell(r - 1)
    earlier = cell(r - 2)
    hit1, hit2 = set(), set()
    for a, b in combinations(entries, 2):
        n = a + b
        if n in entries:
            g = gcd(a, b)
            if g in previous:
                hit1.add(n)
            if g in earlier:
                hit2.add(n)
    return len(entries), len(entries - hit1), len(entries - hit2), len(entries - hit1 - hit2)


def counts(primes):
    # A missing edge allows the two primes to occur together.
    r = len(primes)
    products = {s * t: (s, t) for s, t in combinations_with_replacement(primes, 2)}
    allowed = {s: set(primes) for s in primes}
    factors = sorted(products)
    for n, (s, t) in products.items():
        for u in factors:
            if 2 * u >= n:
                break
            if n - u in products and gcd(u, n) == 1:
                allowed[s].discard(t)
                allowed[t].discard(s)
                break

    @lru_cache(None)
    def no_two(pool, remaining):
        if not remaining:
            return 1
        total = 0
        for i, s in enumerate(pool):
            rest = tuple(t for t in pool[i:] if t in allowed[s])
            total += no_two(rest, remaining - 1)
        return total

    unmarked = tuple(t for t in primes if t - 2 not in primes)
    return (
        comb(2 * r - 2, r - 1),
        comb(len(unmarked) + r - 2, r - 1),
        no_two(primes, r - 1),
        no_two(unmarked, r - 1),
    )


if __name__ == "__main__":
    primes = tuple(n for n in range(2, 400) if all(n % d for d in range(2, isqrt(n) + 1)))
    print("r p total missing1 missing2 missing_both")
    for r in [3, 4, 5, 6, 7, 8, 9, 10, 12, 16, 20, 24, 32, 40, 50, 64]:
        row = primes[:r]
        result = counts(row)
        if r <= 7:
            assert direct(row) == result
        print(r, row[-1], *result)
