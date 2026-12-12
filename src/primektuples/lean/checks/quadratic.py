"""Joint survival of 6k-1 and 6k+1 under independently chosen power cutoffs.

The last member belongs to [25, P**2). Counts use integer comparisons only.
Example: python quadratic.py 1009 3163 9973 31607 100003 --grid
"""
import argparse
from bisect import bisect_right
import csv
from math import log
import sys

import numpy as np

from survival import densities, primes_through


PCT = (80, 85, 90, 92, 94, 95, 96, 97, 98, 99, 100)


def joint_profiles(primes, endpoints, block_size=3_000_000):
    """Yield cumulative counts with rows for a and columns for a+2.

    Each index labels the last cutoff survived by that member. The final
    index means prime. At p >= 5 all cutoffs remove multiples of 2 and 3.
    """
    codes = len(PCT) + 1
    hist = np.zeros((codes, codes), dtype=np.int64)
    powers = [p**100 for p in primes]
    rho = densities(primes)[1]
    expected = 0.0
    # 6k+1 >= p**2 iff k >= ceil((p**2-1)/6).
    starts = [(p*p+4)//6 for p in primes]
    # The inverse of 6 modulo each prime >= 5 determines both progressions.
    inv = [0, 0] + [pow(6, -1, p) for p in primes[2:]]
    first = 2
    dtype = np.uint16 if len(primes) < 65536 else np.uint32
    while first < len(primes)-1:
        start = starts[first]
        end = first + 1
        while end+1 < len(primes) and starts[end+1]-start <= block_size:
            end += 1
        left, right = np.full((2, starts[end]-start), end+1, dtype=dtype)
        for t in range(end-1, 1, -1):
            p = primes[t]
            left[(inv[t]-start) % p::p] = t+1
            right[(-inv[t]-start) % p::p] = t+1
        for j in range(first, end):
            p, q = primes[j:j+2]
            lo, hi = starts[j]-start, starts[j+1]-start
            cut = np.array([bisect_right(powers, p**k) for k in PCT], dtype=dtype)
            a, b = left[lo:hi], right[lo:hi]
            keep = (a > cut[0]) & (b > cut[0])
            ranks = np.searchsorted(cut, a[keep]) * codes + np.searchsorted(cut, b[keep])
            hist += np.bincount(ranks, minlength=codes**2).reshape(hist.shape)
            expected += (q*q-p*p)*rho[j+1]
            if q in endpoints:
                yield q, expected, hist[1:, 1:].copy()
        first = end


def cells(hist, i, j):
    """PP, CP, PC, CC for respective left and right cutoffs i and j."""
    return (int(hist[-1, -1]), int(hist[i:-1, -1].sum()),
            int(hist[-1, j:-1].sum()), int(hist[i:-1, j:-1].sum()))


def report(primes, endpoints, grid):
    writer = csv.writer(sys.stdout, lineterminator='\n')
    writer.writerow(['P', 'left_pct', 'right_pct', 'PP', 'CP', 'PC', 'CC',
                     'CC_over_E_delta1_delta2', 'CC_PP_over_CP_PC', 'CC_over_PP_log_product'])
    for p, expected, hist in joint_profiles(primes, endpoints):
        for i, u in enumerate(PCT[:-1]):
            for j, v in enumerate(PCT[:-1]):
                if not grid and i != j:
                    continue
                pp, cp, pc, cc = cells(hist, i, j)
                area = (100-u)*(100-v)/10000
                predicted = pp * log((200-u)/u) * log((200-v)/v)
                writer.writerow([p, u, v, pp, cp, pc, cc, f'{cc/(expected*area):.8f}',
                                 f'{cc*pp/(cp*pc):.8f}' if cp*pc else '',
                                 f'{cc/predicted:.8f}' if predicted else ''])


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('P', type=int, nargs='+', help='prime endpoints, at least 7')
    parser.add_argument('--grid', action='store_true', help='also print unequal cutoffs')
    args = parser.parse_args()
    if min(args.P) < 7:
        parser.error('endpoints must be at least 7')
    primes = primes_through(max(args.P))
    if set(args.P).difference(primes):
        parser.error('all endpoints must be primes')
    report(primes, set(args.P), args.grid)
