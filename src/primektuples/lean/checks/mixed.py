"""Measure mixed pairs and the normalized Mobius divisor sum at gap two.

CP has composite a and prime a+2. PC has prime a and composite a+2.
All starts use the window of a+2. The trial set restricts only the
composite member. The reported signed tail follows from Mobius inversion.
"""
from bisect import bisect_right
import argparse
import csv
from math import fsum, log, prod
import sys

import numpy as np

from survival import densities, primes_through


PCT = (90, 92, 94, 95, 96, 97, 98, 99)


def threshold(P):
    """Integer floor of (P**2)**(2/5)."""
    lo, hi = 1, P
    while lo+1 < hi:
        mid = (lo+hi)//2
        if mid**5 <= P**4:
            lo = mid
        else:
            hi = mid
    return lo


def mobius(limit, primes):
    mu = np.ones(limit+1, dtype=np.int8)
    mu[0] = 0
    for p in primes:
        if p > limit:
            break
        mu[p::p] *= -1
        mu[p*p::p*p] = 0
    return mu


def local_coefficients(D, primes):
    """Coefficients of the short main term for b = pq +/- 2."""
    mu = mobius(D, primes)
    phi = np.arange(D+1, dtype=np.int64)
    for p in primes:
        if p > D:
            break
        phi[p::p] -= phi[p::p] // p
    odd = range(1, D+1, 2)
    return (fsum(mu[d]/phi[d] for d in odd),
            -fsum(mu[d]*log(d)/phi[d] for d in odd))


def powers_below(primes, end):
    """Higher odd prime powers m contribute Lambda(m)/log(m) = 1/k."""
    result = []
    for p in primes[1:]:
        n, k = p*p, 2
        while n < end:
            result.append((n, 1/k))
            n *= p
            k += 1
    return sorted(result)


def profile_mixed(primes, D, block_size=1_000_000):
    """Count one row per side, exponent and quantity.

    Output fields are trials, prime partners, truncated sum, higher prime
    power correction and sum of 1/log(partner) over all trials.
    Even composites never survive these cutoffs.
    """
    if not 1 <= D <= primes[-1]:
        raise ValueError('require 1 <= D <= P')
    mu = mobius(D, primes)
    divisors = [(d, int(mu[d]), mu[d]*log(d)) for d in range(3, D+1, 2) if mu[d]]
    powers = [p**100 for p in primes]
    rho = densities(primes)[1]
    prime_powers = powers_below(primes, primes[-1]**2)
    result = np.zeros((2, len(PCT)+1, 5))
    expected = 0.
    first = 2
    while first < len(primes)-1:
        start = primes[first]**2-2
        end = first+1
        while end+1 < len(primes) and primes[end+1]**2-start <= 2*block_size:
            end += 1
        size = (primes[end]**2-start)//2
        # The block includes the smaller member before its first window.
        least = np.full(size, end+1, dtype=np.int32)
        for t in range(end-1, 0, -1):
            p = primes[t]
            least[((-start)*((p+1)//2)) % p::p] = t+1
        corr = np.zeros(size)
        for n, weight in prime_powers[bisect_right(prime_powers, (start, -1)):]:
            if n >= primes[end]**2:
                break
            corr[(n-start)//2] = weight
        # sum mu(d) - sum mu(d)log(d)/log(m) on odd m in this block
        s0 = np.ones(size, dtype=np.int32)
        s1 = np.zeros(size)
        for d, sign, weight in divisors:
            idx = ((-start)*((d+1)//2)) % d
            s0[idx::d] += sign
            s1[idx::d] += weight
        for j in range(first, end):
            p, q = primes[j:j+2]
            lo = (p*p-start)//2-1
            hi = (q*q-start)//2-1
            cut = np.array([bisect_right(powers, p**k) for k in PCT])
            expected += (q*q-p*p)*rho[j+1]
            for side in (0, 1):
                hit = least[lo+side:hi+side]
                valid = np.flatnonzero((hit > cut[0]) & (hit <= j+1))
                bins = np.searchsorted(cut, hit[valid])
                other = lo + 1-side + valid
                invlog = 1/np.log(start + 2*other)
                short = s0[other] - s1[other]*invlog
                weights_by_column = (None, least[other] > j+1, short, corr[other], invlog)
                for col, weights in enumerate(weights_by_column):
                    result[side, :, col] += np.bincount(bins, weights, minlength=len(cut)+1)
        first = end
    return expected, result[:, :0:-1, :].cumsum(axis=1)[:, ::-1, :]


def report(P, D):
    primes = primes_through(P)
    if P < 7 or primes[-1] != P or not 1 <= D <= P:
        raise ValueError('require prime P >= 7 and 1 <= D <= P')
    expected, result = profile_mixed(primes, D)
    A, B = local_coefficients(D, primes)
    # Truncate the Euler product with relative error below 0.0000011.
    singular = 2*prod(1-1/(p-1)**2 for p in primes_through(1_000_000)[1:])
    writer = csv.writer(sys.stdout, lineterminator='\n')
    writer.writerow(['P', 'D', 'side', 'pct', 'trials', 'mixed', 'short', 'tail', 'prime_powers',
                     'E', 'mixed_slope', 'short_slope', 'tail_slope', 'mixed_over_E_lambda',
                     'sum_invlog', 'cutoff_slope', 'centered_tail_slope', 'short_error_slope'])
    for side, name in enumerate(('CP', 'PC')):
        for k, (trials, count, short, higher, invlog) in zip(PCT, result[side]):
            tail = count + higher - short
            scale = expected*(100-k)/100
            main = A*trials + B*invlog
            shift = singular*invlog - main
            values = [short, tail, higher, expected, count/scale, short/scale, tail/scale,
                      count/(expected*log((200-k)/k)), invlog, shift/scale, (tail-shift)/scale,
                      (short-main)/scale]
            writer.writerow([P, D, name, k, int(trials), int(count), *(f'{x:.9f}' for x in values)])


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('P', type=int, help='prime endpoint, at least 7')
    parser.add_argument('--D', type=int, help='divisor limit, default floor(P**(4/5))')
    args = parser.parse_args()
    report(args.P, args.D if args.D is not None else threshold(args.P))
