"""Finite checks for chen/MARKS.md, using integer cutoffs throughout."""
from collections import Counter
from math import isqrt
from sys import argv

from pair_results import factors, root, table


def switched(x, h, least, primes):
    # Enumerate (a,b,c) in the source order. The third prime can be smaller
    # than either of the first two. p=1 passes the roughness test.
    hits = Counter()
    for a in primes:
        if a**3 > x:
            break
        if a**10 <= x:
            continue
        for b in primes:
            if a*b*b > x:
                break
            if b**3 <= x:
                continue
            for c in primes:
                p = a*b*c - h
                if p + h > x:
                    break
                if p == 1 or (p > 1 and least[p]**4 > x):
                    hits[p] += 1
    return hits


def check(x, h, least, primes):
    hits = switched(x, h, least, primes)
    sieve = exceptional = middle = extra = 0
    pairs, balanced, light, triples = (set() for _ in range(4))
    for p in primes:
        if p > x:
            break
        n = p + h
        f = factors(n, least)
        if any(q > 2 and q**10 <= x for q in f):
            continue
        sieve += 1
        k = sum(q**10 > x and q**3 <= x for q in set(f))
        middle += k
        if p == 2 or p**10 <= x**9 or x < n or len(set(f)) != len(f):
            exceptional += 1
            extra += k
            continue
        extra += max(0, k - 2)
        band = any(q**3 > x and q*q <= n for q in f)
        if k == 0:
            assert len(f) <= 2 and not hits[p]
            assert band == (len(f) == 2)
            (balanced if band else pairs).add(p)
        elif k == 1:
            assert len(f) in (2, 3)
            assert band == (len(f) == 3) == bool(hits[p])
            (triples if band else light).add(p)
        else:
            assert len(f) >= 3

    # Independently enumerate the larger-modulus progressions.
    unmarked = pairs | balanced
    exact, loose = Counter(), Counter()
    for q in primes:
        if q > isqrt(x):
            break
        if q <= root(x, 3):
            continue
        for n in range(q, x+1, q):
            if n-h in unmarked:
                loose[n-h] += 1
                if q*q <= n:
                    exact[n-h] += 1
    assert exact == Counter(balanced)
    assert set(loose) == balanced
    t, b, l, j = map(len, (pairs, balanced, light, triples))
    omega = sum(hits.values())
    surplus = extra + omega - j
    assert 2*t + 2*b + l + j + middle + 2*exceptional == 2*sieve + extra
    assert 2*t + 2*b + l + middle + omega + 2*exceptional == 2*sieve + surplus
    if x > 1024 and x % 2:
        assert hits <= switched(x+1, h, least, primes)
    print(x, h, sieve, exceptional, middle, t, b, l, j, omega, extra, surplus,
          sum(loose.values()) - b)


if __name__ == "__main__":
    print("x h S E M T B L J Omega F surplus loose_extra")
    for x in map(int, argv[1:] or [59048, 59049, 59050, 100000, 1000000]):
        assert x >= 100
        least = table(x + 6)
        primes = [p for p in range(2, x+2) if least[p] == p]
        for h in (2, 6):
            check(x, h, least, primes)
