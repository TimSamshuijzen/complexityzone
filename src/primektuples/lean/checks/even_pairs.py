"""All odd starts, squarefree complementary weights, and the gap-two transfer."""
import csv
from math import isqrt, log, prod
import sys

import numpy as np
from numba import njit

from complement import unitary_score
from survival import primes_through


@njit
def factor_segment(first, count, primes):
    """Factor a segment of consecutive odd integers, including the last partner."""
    rest = first + 2*np.arange(count, dtype=np.int64)
    factors = np.empty((count, 10), dtype=np.int64)
    sizes = np.zeros(count, dtype=np.int64)
    keep = np.ones(count, dtype=np.bool_)
    for p in primes:
        if p == 2:
            continue
        if p*p > rest.size*2 + first - 2:
            break
        for i in range(((-first) % p)*((p+1)//2) % p, count, p):
            if keep[i]:
                rest[i] //= p
                if rest[i] % p == 0:
                    keep[i] = False
                else:
                    factors[i, sizes[i]] = p
                    sizes[i] += 1
    for i in range(count):
        if not keep[i]:
            sizes[i] = 0
        elif rest[i] > 1:
            factors[i, sizes[i]] = rest[i]
            sizes[i] += 1
    return sizes, factors


@njit
def scores(first, count, primes):
    sizes, factors = factor_segment(first, count, primes)
    w = np.zeros(count)
    work = np.empty(1 << 10, dtype=np.int64)
    for i in range(count):
        if sizes[i] == 0:
            continue
        k = sizes[i]
        n = first + 2*i
        if k == 1:
            w[i] = 1.
        elif k == 2:
            w[i] = 2*log(factors[i, 0])/log(n)
        elif k >= 4 and k % 2 == 0 and factors[i, k-1]**2 < n:
            w[i] = unitary_score(n, factors[i], k, work)
    return sizes, w


@njit
def add_segment(size, w, mass, absolute):
    for i in range(len(w)-1):
        a, b = size[i], size[i+1]
        term = w[i]*w[i+1]
        mass[a, b] += term
        absolute[a, b] += abs(term)


def prefixes(endpoints, segment=131072):
    """Each endpoint includes starts n <= x and tests n+2 even when n+2 > x."""
    if not endpoints or not (3 <= min(endpoints) <= max(endpoints) <= 10**10):
        raise ValueError("use endpoints from 3 to 10^10")
    primes = np.array(primes_through(isqrt(max(endpoints)+2)), dtype=np.int64)
    first = 3
    mass, absolute = np.zeros((2, 11, 11))
    for x in sorted(endpoints):
        while first <= x:
            count = min(segment, (x-first)//2+1)
            size, w = scores(first, count+1, primes)
            add_segment(size, w, mass, absolute)
            first += 2*count
        yield x, mass.copy(), absolute.copy()


def summarize(m, a):
    pp = m[1, 1]
    ph, hp, hh = m[1].sum(), m[:, 1].sum(), m.sum()
    ee = m[2:, 2:].sum()
    mixed = m[2, 4]+m[4, 2]
    rest = m[6:, 2:].sum() + m[2:6, 6:].sum()
    return (pp, ph, hp, hh, ee, hh-ph-hp, m[2, 2], mixed, m[4, 4], rest, a[2:, 2:].sum())


def output(writer, endpoints=(10**5, 10**6, 10**7, 10**8)):
    singular = 2*prod(1-1/(p-1)**2 for p in primes_through(10**6)[1:])
    writer.writerow("x,twins,scale,PP,PH,HP,HH,EE,EE_minus_PP,E22,E24_plus_E42,E44,rest,abs_EE".split(","))
    for x, m, a in prefixes(endpoints):
        scale = singular*x/log(x)**2
        row = summarize(m, a)
        writer.writerow([x, int(row[0]), f"{scale:.12g}", *(f"{v/scale:.12g}" for v in row)])


if __name__ == "__main__":
    output(csv.writer(sys.stdout, lineterminator="\n"))
