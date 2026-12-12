"""Follow singletons and twins through every sieve step in prime-square windows.

Run with Python 3 and NumPy. The upper endpoint P**2 is excluded.
    python survival.py 9973
    python survival.py 9973 --trace 97
    python survival.py 31607 --csv

--trace emits one window, identified by its lower prime. The default experiment
starts with 5**2. A twin belongs to the window containing its larger member.
"""
import argparse
from bisect import bisect_right
import csv
from math import isqrt, log
import sys

import numpy as np


def primes_through(n):
    sieve = bytearray([1]) * (n + 1)
    sieve[:2] = bytes(2)
    for p in range(2, isqrt(n) + 1):
        if sieve[p]:
            sieve[p * p::p] = bytes((n - p * p) // p + 1)
    return [p for p, flag in enumerate(sieve) if flag]


def densities(primes):
    # Index zero is the initial unfiltered state.
    single, twin = [1.0], [1.0]
    for p in primes:
        single.append(single[-1] * (1 - 1 / p))
        twin.append(twin[-1] * (1 - (1 if p == 2 else 2) / p))
    return np.array([single, twin])


def histories(primes, first=2, block_size=2_000_000):
    """Emit counts of singles, pairs and pairs with two composite members.

    Sieve consecutive windows together. Assign each member the index of its
    least prime factor, or a marker larger than every index in this block.
    Prefix sums of first eliminations give exact counts at *all* depths.
    """
    while first < len(primes) - 1:
        start = primes[first] ** 2 - 2
        end = first + 1
        while end + 1 < len(primes) and primes[end + 1] ** 2 - start <= block_size:
            end += 1
        least = np.full(primes[end] ** 2 - start, end + 1, dtype=np.int32)
        for i in range(end, 0, -1):
            p = primes[i - 1]
            least[(-start) % p::p] = i
        for j in range(first, end):
            lo = primes[j] ** 2 - start
            hi = primes[j + 1] ** 2 - start
            first_hit = least[lo:hi]
            other_hit = least[lo - 2:hi - 2]
            twin_hit = np.minimum(first_hit, other_hit)
            # At full depth the survivors are exactly primes. Exclude pairs
            # with a prime member from the third curve even at the initial step.
            neither = np.where((first_hit <= j + 1) & (other_hit <= j + 1), twin_hit, 0)
            deaths = np.array([np.bincount(h, minlength=end + 2)[:j + 2]
                               for h in (first_hit, twin_hit, neither)])
            yield j, (hi - lo) - deaths.cumsum(axis=1)
        first = end


DIVISORS = (2, 4, 8, 16, 32)
POWERS = range(101)


def profile(primes):
    """Aggregate at p_n/d and p_n**(i/100), using exact integer comparisons."""
    labels = [('divisor', d) for d in DIVISORS] + [('power_pct', k) for k in POWERS]
    counts = np.zeros((3, len(labels)), dtype=np.int64)
    means = np.zeros((2, len(labels)), dtype=float)
    rho = densities(primes)
    powers = [p ** 100 for p in primes]
    for j, survivors in histories(primes):
        p, q = primes[j:j + 2]
        cuts = [bisect_right(primes, p // d) for d in DIVISORS]
        cuts += [bisect_right(powers, p ** k) for k in POWERS]
        counts += survivors[:, cuts]
        means += (q * q - p * p) * rho[:, cuts]
    return labels, counts, means


def report(primes, full):
    labels, counts, means = profile(primes)
    writer = csv.writer(sys.stdout, lineterminator='\n')
    writer.writerow(['kind', 'value', 'singles', 'twins', 'mean1', 'mean2', 'bias1',
                     'bias2', 'bias2_over_bias1_sq', 'loss_over_final_mean', 'scaled_loss',
                     'both_prime', 'one_prime', 'both_composite'])
    for j, (kind, value) in enumerate(labels):
        if not full and kind == 'power_pct' and value % 10:
            continue
        r1, r2 = counts[:2, j] / means[:, j]
        loss = (counts[1, j] - counts[1, -1]) / means[1, -1]
        values = [*means[:, j], r1, r2, r2 / r1**2, loss, loss * log(primes[-1])]
        both = counts[1, -1]
        neither = counts[2, j]
        mixed = counts[1, j] - both - neither
        writer.writerow([kind, value, *counts[:2, j], *(f'{x:.9f}' for x in values),
                         both, mixed, neither])


def trace(primes, p):
    i = primes.index(p)
    _, counts = next(histories(primes[:i + 2], first=i))
    counts = counts[:2]
    writer = csv.writer(sys.stdout, lineterminator='\n')
    writer.writerow(['cutoff', 'singles', 'twins', 'singles_removed', 'twins_removed'])
    for j, cutoff in enumerate([1] + primes[:i + 1]):
        writer.writerow([cutoff, *counts[:, j], *(counts[:, max(j - 1, 0)] - counts[:, j])])


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('P', type=int, nargs='?', default=9973, help='prime upper endpoint')
    options = parser.add_mutually_exclusive_group()
    options.add_argument('--csv', action='store_true', help='include every percentage exponent')
    options.add_argument('--trace', type=int, help='lower prime of one window')
    args = parser.parse_args()
    if args.P < 7:
        parser.error('P must be a prime at least 7')
    primes = primes_through(args.P)
    if primes[-1] != args.P:
        parser.error(f'P must be prime. Try {primes[-1]}.')
    if args.trace is None:
        report(primes, args.csv)
    elif args.trace not in primes[2:-1]:
        parser.error('trace needs a prime between 5 and P-1')
    else:
        trace(primes, args.trace)
