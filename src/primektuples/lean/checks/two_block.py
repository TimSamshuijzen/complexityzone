"""Two-block weights, divided by singular_series * sum(1/log b).

Run python -B checks/two_block.py from the Lean directory. Each row is
one range of the smaller whole prime-power block. The independent model
uses only partner sizes. The local estimate uses the actual divisors.
Use --intervals for prime blocks grouped by log d / log b.
"""
import csv
from math import isqrt, log, prod
import sys

import numpy as np
from numba import njit

from cancellation import trial_blocks
from survival import primes_through


EDGES = (1, 10, 100, 1000, 10000)
TERMS = 42


def blocks_through(P):
    """Odd prime powers d and their base primes p."""
    pairs = []
    for p in primes_through(P)[1:]:
        d = p
        while d <= P:
            pairs.append((d, p))
            d *= p
    return sorted(pairs)


@njit
def moments(partners, squares, logP, terms):
    """Accumulate the log moments only where d^2 < b, for each d.

    The geometric expansion has ratio log d / log b < 1/2. Grouping by
    the last admitted d permits one reverse cumulative sum for all d.
    """
    hist = np.zeros((len(squares), terms))
    for b in partners:
        i = np.searchsorted(squares, b)-1
        if i < 0:
            continue
        t = 1/log(b)
        w = t*t
        for j in range(terms):
            hist[i, j] += w
            w *= logP*t
    for i in range(len(squares)-1, 0, -1):
        for j in range(terms):
            hist[i-1, j] += hist[i, j]
    return hist


@njit
def classify(partners, primes, singular, edges, cuts=None):
    # Per class record divisor hits, local estimate, prime cofactors,
    # their score, higher prime-power cofactors and their score.
    result = np.zeros((2, len(edges), 6))
    blocks = np.empty(64, dtype=np.int64)
    bases = np.empty(64, dtype=np.int64)
    for b in partners:
        n = b
        k = 0
        for p in primes:
            if p*p > n:
                break
            if n % p == 0:
                u = 1
                while n % p == 0:
                    u *= p
                    n //= p
                bases[k] = p
                blocks[k] = u
                k += 1
        if n > 1:
            blocks[k] = bases[k] = n
            k += 1
        for i in range(k):
            d, p = blocks[i], bases[i]
            q = b//d
            if d >= q:
                continue
            if cuts is None:
                j = np.searchsorted(edges, d, side='right')-1
            else:
                j = 0
                while j < cuts.shape[1] and b < cuts[d-1, j]:
                    j += 1
            r = int(d != p)
            w = 2*log(d)/log(b)
            result[r, j, 0] += 1
            result[r, j, 1] += w*singular*(p-1)/((p-2)*log(q))
            if k == 2:
                column = 2 if q == bases[1-i] else 4
                result[r, j, column] += 1
                result[r, j, column+1] += w
    return result


def estimate(P, pairs, accumulated, W=None):
    """Mass 1/d. In a shift average only primes dividing W get the local factor."""
    ans = np.zeros((2, len(EDGES)))
    for (d, p), coeff in zip(pairs, accumulated):
        t = log(d)/log(P)
        value = np.polynomial.polynomial.polyval(t, coeff)
        j = np.searchsorted(EDGES, d, side='right')-1
        rho = (p-1)/(p-2) if W is None or W % p == 0 else 1.
        ans[int(d != p), j] += 2*log(d)*rho/d*value
    return ans


def experiment(P, pct):
    primes = np.array(primes_through(P), dtype=np.int64)
    pairs = blocks_through(P)
    squares = np.array([d*d for d, _ in pairs], dtype=np.int64)
    singular = 2*prod(1-1/(p-1)**2 for p in primes_through(1_000_000)[1:])
    for side, name in enumerate(('CP', 'PC')):
        hits = np.zeros((2, len(EDGES), 6))
        sums = np.zeros((len(pairs), TERMS))
        R, n = 0., 0
        for b, _ in trial_blocks(P, side, exponents=(pct,)):
            R += (1/np.log(b)).sum()
            n += len(b)
            sums += moments(b, squares, log(P), TERMS)
            hits += classify(b, primes, singular, np.array(EDGES, dtype=np.int64))
        predictions = estimate(P, pairs, sums)/R
        for r, kind in enumerate(('prime', 'power')):
            for j, lower in enumerate(EDGES):
                if lower >= P:
                    continue
                count, local, primes_q, value, powers_q, correction = hits[r, j]
                yield [P, name, pct, kind, lower, n, int(count), int(primes_q), int(powers_q),
                       f'{R:.10f}', f'{predictions[r, j]:.10f}', f'{local/(singular*R):.10f}',
                       f'{value/(singular*R):.10f}', f'{correction/(singular*R):.10f}']


def band_cuts(P):
    """For x=log d/log b, the least b at which x <= 1/16, 1/4, 2/5.

    Entries above the endpoint saturate at P^2. Ceiling square roots
    make the 2/5 comparison exact even when d^5 is a square.
    """
    top = P*P
    return np.array([[min(top, d**16), min(top, d**4), min(top, isqrt(d**5-1)+1)]
                     for d in range(1, P+1)], dtype=np.int64)


def intervals(P, pct):
    primes = np.array(primes_through(P), dtype=np.int64)
    cuts = band_cuts(P)
    singular = 2*prod(1-1/(p-1)**2 for p in primes_through(1_000_000)[1:])
    bands = ('0', '1/16', '1/4', '2/5', '1/2')
    for side, name in enumerate(('CP', 'PC')):
        hits = np.zeros((2, 4, 6))
        R = 0.
        for b, _ in trial_blocks(P, side, exponents=(pct,)):
            R += (1/np.log(b)).sum()
            hits += classify(b, primes, singular, np.arange(4), cuts)
        for j in range(4):
            count, local, primes_q, value, powers_q, correction = hits[0, j]
            yield [P, name, pct, bands[j], bands[j+1], int(count), int(primes_q), int(powers_q),
                   f'{local/(singular*R):.10f}', f'{value/(singular*R):.10f}',
                   f'{correction/(singular*R):.10f}']


if __name__ == '__main__':
    writer = csv.writer(sys.stdout, lineterminator='\n')
    if sys.argv[1:] == ['--intervals']:
        writer.writerow(['P', 'side', 'pct', 'left', 'right', 'prime_hits', 'prime_q', 'power_q',
                         'local', 'prime_score', 'power_score'])
        for endpoint in (1009, 3163, 9973, 31607, 100003):
            writer.writerows(intervals(endpoint, 99))
        sys.exit()
    writer.writerow(['P', 'side', 'pct', 'small_block', 'd_min', 'trials', 'hits',
                     'prime_q', 'power_q', 'R', 'size_model', 'local', 'prime_score', 'power_score'])
    for endpoint in (1009, 3163, 9973, 31607, 100003):
        writer.writerows(experiment(endpoint, 99))
