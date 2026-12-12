"""Direct factorization of retained partners. Uses NumPy and Numba.

This check never reads the previous prime counts. It reports the positive
and negative parts of the finite signed weight by total factor count.
"""
from math import prod
import csv
import sys

import numpy as np
from numba import njit

from cancellation import basis, kernel, levels, trial_blocks
from survival import densities, primes_through


@njit
def classify(partners, primes, y, D, indices, coeff):
    # With signed 64-bit inputs there are fewer than 64 prime factors.
    out = np.zeros((64, 4))
    for b in partners:
        if y == 5 and (b % 3 == 0 or b % 5 == 0):
            continue
        n = b
        count = 0
        least = b
        for p in primes:
            if p*p > n:
                break
            if n % p == 0:
                least = min(least, p)
                while n % p == 0:
                    n //= p
                    count += 1
        if n > 1:
            count += 1
            least = min(least, n)
        if least <= y:
            continue
        w = 1.
        for j in range(len(indices)):
            if b % indices[j] == 0:
                w += coeff[j]
        out[count, 0] += 1
        out[count, 1] += max(w, 0.)
        out[count, 2] += min(w, 0.)
        out[count, 3] += int(least > D)
    return out


def run(P=100003, pct=99, y=5):
    B, D = levels(P)
    low, lo = kernel(basis(B))
    high, hi = kernel(basis(D))
    indices = np.array(sorted(set(hi)-{1}), dtype=np.int64)
    primes = np.array(primes_through(P), dtype=np.int64)
    rho = densities(primes.tolist())[1]
    scale = np.dot(np.diff(primes[2:]**2), rho[3:-1])*(100-pct)/100
    singular = 2*prod(1-1/(p-1)**2 for p in primes_through(1_000_000)[1:])
    writer = csv.writer(sys.stdout, lineterminator='\n')
    writer.writerow(['P', 'side', 'pct', 'y', 'omega_total', 'count', 'positive',
                     'negative', 'net', 'above_D'])
    for side, name in enumerate(('CP', 'PC')):
        blocks = [b[b > D] for b, _ in trial_blocks(P, side, exponents=(pct,))]
        n = sum(len(b) for b in blocks)
        R = sum((1/np.log(b)).sum() for b in blocks)
        a = (1/low-singular*R/n)/(1/low-1/high)
        coeff = np.array([(1-a)*lo.get(d, 0)+a*hi[d] for d in indices])
        result = sum(classify(b, primes, y, D, indices, coeff) for b in blocks)
        for k, (count, pos, neg, above) in enumerate(result):
            if count:
                writer.writerow([P, name, pct, y, k, int(count), f'{pos/scale:.9f}',
                                 f'{neg/scale:.9f}', f'{(pos+neg)/scale:.9f}', int(above)])


if __name__ == '__main__':
    run()
