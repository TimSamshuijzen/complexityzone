"""Evaluate the two centered prime tests on each determinant line."""
from bisect import bisect_left
import csv
from math import isqrt, log, prod
import sys

import numpy as np
from numba import njit

from cancellation import trial_blocks
from survival import primes_through


def domains(P, side, pct=99):
    """p and q limits from the exact trial rule. r limits from 1/4 < x <= 2/5."""
    primes = primes_through(P)
    cutoffs = [r**pct for r in primes]
    p_ranges = []
    r_ranges = []
    X = P*P
    for p in primes[2:-1]:
        upper = primes[min(bisect_left(cutoffs, p**100), len(primes)-1)]
        last = (upper**2-1-2*(1-side))//p
        if last >= p:
            p_ranges.append((p, last))
    for r in primes[1:]:
        low = isqrt(r**5-1)+1
        if low >= X:
            break
        r_ranges.append((r, low, min(r**4, X)-1))
    return np.array(p_ranges, dtype=np.int64), np.array(r_ranges, dtype=np.int64)


@njit
def inverse(p, r):
    # p and r are distinct primes.
    a, b, x, y = p, r, 1, 0
    while b:
        k = a//b
        a, b, x, y = b, a-k*b, y, x-k*y
    return x % r


@njit
def line_counts(p_ranges, r_ranges, gap, prime, bases):
    # The five sums are PP, Pg, gP, gg, and the directly centered product.
    ans = np.zeros((len(bases), 5))
    candidates = both = 0
    for p, last in p_ranges:
        for r, low, high in r_ranges:
            if low > p*last+gap:
                break
            if p == r or high < p*p+gap:
                continue
            left = max(p, (low-gap+p-1)//p)
            right = min(last, (high-gap)//p)
            residue = (-gap*inverse(p, r)) % r
            q0 = left+(residue-left) % r
            for q in range(q0, right+1, r):
                b = p*q+gap
                s = b//r
                candidates += 1
                Pq = int(prime[q])
                Ps = int(prime[s])
                both += Pq*Ps
                weight = 2*log(r)/log(b)
                gq = 1/log(q)
                gs = 1/log(s)
                for j, t in enumerate(bases):
                    gq *= 0. if q % t == 0 else t/(t-1)
                    gs *= 0. if s % t == 0 else t/(t-1)
                    ans[j, 0] += weight*Pq*Ps
                    ans[j, 1] += weight*Pq*gs
                    ans[j, 2] += weight*gq*Ps
                    ans[j, 3] += weight*gq*gs
                    ans[j, 4] += weight*(Pq-gq)*(Ps-gs)
    return candidates, both, ans


def experiment(P, side):
    bases = np.array([2, 3, 5, 7, 11, 13, 17], dtype=np.int64)
    p_ranges, r_ranges = domains(P, side)
    bound = max(int(p_ranges[:, 1].max()), max(high//r for r, _, high in r_ranges))
    prime = np.ones(bound+1, dtype=np.bool_)
    prime[:2] = False
    for p in range(2, isqrt(bound)+1):
        if prime[p]:
            prime[p*p::p] = False
    candidates, both, values = line_counts(p_ranges, r_ranges, 2-4*side, prime, bases)
    R = sum((1/np.log(b)).sum() for b, _ in trial_blocks(P, side, exponents=(99,)))
    singular = 2*prod(1-1/(p-1)**2 for p in primes_through(1_000_000)[1:])
    for w, row in zip(np.cumprod(bases), values):
        main = row[1]+row[2]-row[3]
        yield [P, ('CP', 'PC')[side], 99, w, candidates, both,
               *(f'{x/(singular*R):.10f}' for x in (*row[:4], main, row[4]))]


if __name__ == '__main__':
    writer = csv.writer(sys.stdout, lineterminator='\n')
    writer.writerow(['P', 'side', 'pct', 'W', 'candidates', 'both', 'PP', 'Pg', 'gP',
                     'gg', 'Pg_plus_gP_minus_gg', 'centered'])
    for endpoint in (1009, 3163, 9973, 31607, 100003):
        for orientation in (0, 1):
            writer.writerows(experiment(endpoint, orientation))
