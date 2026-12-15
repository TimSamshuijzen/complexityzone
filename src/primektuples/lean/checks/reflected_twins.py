"""Exact reflected bounds for unordered pairs of trial primes in the large-product region.

Run with Python 3.10+ and redirect stdout to reflected_twins.csv.
The 'short' rows intersect the region with pq <= x^(9/10).
"""

import csv
import sys
from dataclasses import astuple, dataclass, fields
from functools import lru_cache
from math import gcd, isqrt, prod


def primes_to(y):
    sieve = bytearray([1]) * (y + 1)
    for r in range(2, isqrt(y) + 1):
        if sieve[r]:
            sieve[r*r::r] = bytes((y - r*r) // r + 1)
    return [r for r in range(2, y + 1) if sieve[r]]


def fifth(x):
    u = 0
    while (u + 1)**5 <= x:
        u += 1
    return u


def positions(x, p, q):
    """First slot and length. Write slot = x + 1 + 6k and solve 6k = 1, -1."""
    d = p*q
    k = (1 - 2*p*pow(p, -1, q)) * pow(6, -1, d)
    first = (x + 1 + 6*k) % (6*d)
    return first, 1 + (2*x + 2 - first) // (6*d)


def survivors(x, p, q, first, length, wheel):
    """Recover the original starts by inverting the two halves of the reflection."""
    for j in range(length):
        z = first + 6*p*q*j - x - 2
        if gcd(z*(z + 2), wheel) == 1:
            yield z if z >= 0 else -z - 2


@lru_cache(maxsize=1024)
def local_masks(length, r, step):
    return {sum(1 << j for j in range(length)
                if (a + step*j) % r and (a + step*j + 2) % r)
            for a in range(r)}


@lru_cache(maxsize=256)
def masks(length, key):
    """All feasible survivor masks after choosing one common phase at each prime."""
    if not key:
        return frozenset([(1 << length) - 1])
    r, step = key[-1]
    local = local_masks(length, r, step)
    return frozenset(h & m for h in masks(length, key[:-1]) for m in local)


@lru_cache(maxsize=4096)
def largest(length, key):
    options = masks(length, key)
    best = max(m.bit_count() for m in options)
    return best, tuple(m for m in options if m.bit_count() == best)


def extends(mask, length, d, primes, best):
    for r in primes:
        if r > 2*best:
            break
        if not any(mask & m == mask for m in local_masks(length, r, 6*d % r)):
            return False
    return True


def capacity(primes, d, length):
    """Compute rhoTwo(u, 6*d, length) for primes the list through u.

    The residues at 2 and 3 allow all positions with phase 5 mod 6.
    At each other prime, negating the step and replacing a by -a-2
    gives the same survivor masks. CRT allows independent phase choices.
    """
    best = length
    key = ()
    for index, r in enumerate(primes):
        if r <= 3:
            continue
        if r > 2*best:
            break
        # Large products of local mask sets are rarely necessary. Try to
        # extend a maximizing set from the previous primes first.
        if key and r >= 13 and any(extends(m, length, d, primes[index:], best)
                                  for m in optimal):
            return best
        e = 6*d % r
        key += ((r, min(e, r-e)),)
        best, optimal = largest(length, key)
    return best


@dataclass
class Totals:
    cells: int = 0
    separate: int = 0
    span: int = 0
    slots: int = 0
    rho_two: int = 0
    actual: int = 0
    prefix: int = 0
    shortened: int = 0
    nonempty: int = 0
    slots_ge3: int = 0
    rho_ge3: int = 0
    max_slots: int = 0
    max_rho: int = 0
    max_actual: int = 0

    def add(self, x, d, length, cap, count, early):
        self.cells += 1
        self.separate += 2*(x // (6*d) + 1)
        self.span += (x+1) // (3*d) + 1
        self.slots += length
        self.rho_two += cap
        self.actual += count
        self.prefix += early
        self.shortened += cap < length
        self.nonempty += count > 0
        if length >= 3:
            self.slots_ge3 += length
            self.rho_ge3 += cap
        self.max_slots = max(self.max_slots, length)
        self.max_rho = max(self.max_rho, cap)
        self.max_actual = max(self.max_actual, count)


def other_hits(m, specified, initial_cutoff, y, primes):
    """Count distinct additional trial divisors of a member hit by specified."""
    assert m > 0 and m % specified == 0
    while m % specified == 0:
        m //= specified
    count = 0
    for r in primes:
        if r*r > m:
            break
        if m % r == 0:
            count += 1
            while m % r == 0:
                m //= r
    return count + (initial_cutoff < m <= y)


def experiment(x, tail_hits=None):
    u = fifth(x)
    initial = primes_to(u)
    wheel = prod(initial)
    y = isqrt(x)
    trials = [r for r in primes_to(y) if r > u]
    full, short = Totals(), Totals()
    power9 = x**9
    for i, p in enumerate(trials):
        v = min(x, p*((u+1)**3 + 1) - 3)
        for q in trials[i+1:]:
            d = p*q
            if d*(u+1) <= x+2:
                continue
            first, length = positions(x, p, q)
            cap = capacity(initial, d, length) if length >= 3 else length
            in_tail = d**10 > power9
            count = early = 0
            for n in survivors(x, p, q, first, length, wheel):
                count += 1
                early += n <= v
                if in_tail and tail_hits is not None:
                    left, right = (p, q) if n % p == 0 else (q, p)
                    t = 2 + other_hits(n, left, u, y, trials)
                    t += other_hits(n+2, right, u, y, trials)
                    assert 2 <= t <= 6
                    tail_hits[t] += 2
            assert count <= cap <= length <= (x+1)//(3*d) + 1 <= u
            full.add(x, d, length, cap, count, early)
            if not in_tail:
                short.add(x, d, length, cap, count, early)
            else:
                assert v == x
    return full, short


def main():
    out = csv.writer(sys.stdout, lineterminator="\n")
    if "--hits" in sys.argv:
        out.writerow(["x", "t2", "t3", "t4", "t5", "t6", "twelve_times_credit"])
        for power in range(4, 10):
            x = 10**power
            hits = [0]*7
            full, short = experiment(x, hits)
            assert sum(hits) == 2*(full.actual - short.actual)
            out.writerow([x, *hits[2:], sum((7-t)*hits[t] for t in range(2, 7))])
            sys.stdout.flush()
        return
    out.writerow(["x", "u", "region", *(f.name for f in fields(Totals))])
    for power in range(4, 10):
        x = 10**power
        for name, row in zip(("all", "short"), experiment(x)):
            out.writerow([x, fifth(x), name, *astuple(row)])
        sys.stdout.flush()


if __name__ == "__main__":
    main()
