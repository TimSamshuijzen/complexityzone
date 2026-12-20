"""Exact finite checks of the structure theorems of the multiset grid. Python 3.9+, no dependencies."""

from fractions import Fraction
from itertools import combinations_with_replacement
from math import comb, gcd, lcm, prod

N = 20000
PRIMES = [p for p in range(2, N + 1) if all(p % q for q in range(2, int(p**0.5) + 1))]
ROW = {p: i + 1 for i, p in enumerate(PRIMES)}


def factors(n):
    out = []
    for p in PRIMES:
        while n % p == 0:
            out.append(p)
            n //= p
        if p * p > n:
            break
    return out + [n] if n > 1 else out


def cell(r, k):
    if r < 1 or k < 1:
        return []
    p = PRIMES[r - 1]
    return sorted(p * prod(m) for m in combinations_with_replacement(PRIMES[:r], k - 1))


def squarefree(n):
    f = factors(n)
    return len(set(f)) == len(f)


def shift(n):
    return prod(PRIMES[ROW[p]] for p in factors(n))


def coords(n):
    f = factors(n)
    return ROW[max(f)], len(f)


def towers(n):
    heights = {}
    for m in range(2, n + 1):
        heights[COORDS[m]] = heights.get(COORDS[m], 0) + 1
    return heights


COORDS = {m: coords(m) for m in range(2, N + 1)}
FIB = [0, 1]
while len(FIB) < 40:
    FIB.append(FIB[-1] + FIB[-2])
CATALAN = [comb(2 * r, r) // (r + 1) for r in range(8)]
OMEGA = [0, 0] + [COORDS[m][1] for m in range(2, N + 1)]
checks = {}

for r in range(1, 8):
    p = PRIMES[r - 1]
    primorial = prod(PRIMES[:r])
    for k in range(1, 8):
        c = cell(r, k)
        left = comb(r + k - 3, k - 2) if k >= 2 else 0
        checks["population"] = checks.get("population", True) and len(c) == comb(r + k - 2, k - 1)
        checks["squarefree count"] = checks.get("squarefree count", True) and (
            sum(map(squarefree, c)) == comb(r - 1, k - 1))
        checks["odd numbers are the shifted row before"] = checks.get(
            "odd numbers are the shifted row before", True) and (
            [n for n in c if n % 2] == sorted(map(shift, cell(r - 1, k))))
        checks["multiples of a prime"] = checks.get("multiples of a prime", True) and all(
            sum(n % q == 0 for n in c) == left for q in PRIMES[: r - 1] + [p * p])
        checks["product of a cell"] = checks.get("product of a cell", True) and (
            prod(c) == p ** comb(r + k - 2, k - 1) * primorial ** comb(r + k - 2, r))
        checks["sum of the Moebius function"] = checks.get("sum of the Moebius function", True) and (
            sum((-1) ** k for n in c if squarefree(n)) == (-1) ** k * comb(r - 1, k - 1))
    checks["rectangle"] = checks.get("rectangle", True) and all(
        sum(len(cell(a, b)) for a in range(1, r + 1) for b in range(1, k + 1)) == comb(r + k, k) - 1
        for k in range(1, 8))

checks["line r + k = d + 2 holds 2^d"] = all(
    sum(comb(d, i) for i in range(d + 1)) == 2**d
    and sum(len(cell(i + 1, d - i + 1)) for i in range(d + 1)) == 2**d for d in range(9))
checks["line r + 2k = m + 3 holds a Fibonacci number"] = all(
    sum(len(cell(m + 1 - 2 * j, j + 1)) for j in range(m + 1)) == FIB[m + 1] for m in range(14))
checks["diagonal and Catalan numbers"] = all(
    len(cell(r + 1, r + 1)) == (r + 1) * CATALAN[r] == len(cell(r + 2, r)) + CATALAN[r] for r in range(7))
checks["row two sums"] = all(sum(cell(2, k + 1)) + 3 * 2 ** (k + 1) == 3 ** (k + 2) for k in range(12))
checks["products, divisors, gcd and lcm"] = all(
    COORDS[a * b] == (max(COORDS[a][0], COORDS[b][0]), COORDS[a][1] + COORDS[b][1])
    and (COORDS[a][0] != COORDS[b][0] or (
        COORDS[gcd(a, b)][0] == COORDS[lcm(a, b)][0] == COORDS[a][0]
        and COORDS[gcd(a, b)][1] + COORDS[lcm(a, b)][1] == COORDS[a][1] + COORDS[b][1]))
    for a in range(2, 141) for b in range(2, 141))

tower_ok = True
for n in [2, 3, 4, 5, 6, 7, 10, 30, 31, 97, 100, 210, 1000, 4096, 9999, 10000, N]:
    h = towers(n)
    tower_ok &= sum(h.values()) == n - 1
    below = {}
    for (r, k), height in h.items():
        p = PRIMES[r - 1]
        if p not in below:
            below[p] = towers(n // p)
        if k >= 2:
            tower_ok &= height == sum(below[p].get((s, k - 1), 0) for s in range(1, r + 1))
        if k == 2:
            tower_ok &= height == min(r, sum(q <= n // p for q in PRIMES[: r + 1]) if n // p < PRIMES[r] else r)
        if n < p * p:
            tower_ok &= height == sum(1 for m in range(1, n // p + 1) if OMEGA[m] == k - 1)
        tower_ok &= (height == comb(r + k - 2, k - 1)) == (p**k <= n)
    tower_ok &= all(((r, k) not in h) == (n < 2 ** (k - 1) * PRIMES[r - 1])
                    for r in range(1, 12) for k in range(1, 12))
checks["towers under a bound"] = tower_ok

for name, good in checks.items():
    print(("ok   " if good else "FAIL ") + name)

print("reciprocals of rows 1 to 6:", ", ".join(
    str(Fraction(1, PRIMES[r] - 1) * prod(Fraction(q, q - 1) for q in PRIMES[:r])) for r in range(6)))
raise SystemExit(0 if all(checks.values()) else 1)
