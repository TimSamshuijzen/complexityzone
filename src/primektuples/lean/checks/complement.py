"""Complementary unitary divisors on the actual mixed trials.

Run python -B checks/complement.py from the Lean directory. NumPy and
Numba are used. No mixed-pair prime counts enter this calculation.
"""
import csv
from math import log, prod
import sys

import numpy as np
from numba import njit

from cancellation import trial_blocks
from survival import densities, primes_through


@njit
def unitary_score(b, blocks, k, workspace):
    """Sum (-1)^omega(d) (log(b/d)-log(d))_+ / log(b) for d || b.

    Each block is a whole prime power. Pair subsets w.r.t. the last
    block, so only 2**(k-1) products need to be stored. Integer comparisons
    determine which side of sqrt(b) contributes, including close products.
    """
    workspace[0] = 1
    length = 1
    for j in range(k-1):
        for i in range(length):
            workspace[length+i] = -blocks[j]*workspace[i]
        length *= 2
    total = 0.
    for i in range(length):
        value = workspace[i]
        d = abs(value)
        e = b//d
        sign = 1 if value > 0 else -1
        if d > e:
            sign *= -1 if k % 2 else 1
        total += sign*abs(log(e)-log(d))
    return total/log(b)


@njit
def classify(partners, primes, max_distinct):
    blocks = np.empty(max_distinct, dtype=np.int64)
    work = np.empty(1 << (max_distinct-1), dtype=np.int64)
    # count, primes, sum, positive, negative, largest discrepancy with
    # closed formulas, count with no block above sqrt, repeat-factor count
    out = np.zeros((max_distinct+1, 8))
    for b in partners:
        n = b
        k = 0
        repeated = False
        for p in primes:
            if p*p > n:
                break
            if n % p == 0:
                u = 1
                while n % p == 0:
                    u *= p
                    n //= p
                repeated |= u > p
                blocks[k] = u
                k += 1
        if n > 1:
            blocks[k] = n
            k += 1
        w = unitary_score(b, blocks, k, work)
        low, high = blocks[0], blocks[0]
        for j in range(1, k):
            low = min(low, blocks[j])
            high = max(high, blocks[j])
        balanced = high <= b//high
        check = w
        if k == 1:
            check = 1.
        elif k == 2:
            check = 2*log(low)/log(b)
        elif k % 2 or not balanced:
            check = 0.
        elif k == 4:
            check = -2*min(2*log(low), log(b)-2*log(high))/log(b)
        out[k, 0] += 1
        out[k, 1] += int(k == 1 and not repeated)
        out[k, 2] += w
        out[k, 3] += max(w, 0.)
        out[k, 4] += min(w, 0.)
        out[k, 5] = max(out[k, 5], abs(check-w))
        out[k, 6] += int(balanced)
        out[k, 7] += int(repeated)
    return out


def experiment(P, pct):
    primes = primes_through(P)
    max_distinct, product = 0, 1
    for p in primes:
        product *= p
        if product >= P**2:
            break
        max_distinct += 1
    rho = densities(primes)[1]
    ps = np.array(primes, dtype=np.int64)
    scale = np.dot(np.diff(ps[2:]**2), rho[3:-1])*(100-pct)/100
    singular = 2*prod(1-1/(p-1)**2 for p in primes_through(1_000_000)[1:])
    for side, name in enumerate(('CP', 'PC')):
        result = np.zeros((max_distinct+1, 8))
        R = 0.
        for b, _ in trial_blocks(P, side, exponents=(pct,)):
            R += (1/np.log(b)).sum()
            part = classify(b, ps, max_distinct)
            part[:, 5] = np.maximum(result[:, 5], part[:, 5])
            result[:, 5] = 0
            result += part
        for k, row in enumerate(result):
            count, prime, net, pos, neg, err, balanced, repeat = row
            if count:
                if err > 1e-12:
                    raise ArithmeticError(f'closed formula mismatch at {P}, {name}, {k}')
                yield [P, name, pct, k, int(count), int(prime), int(balanced), int(repeat),
                       *(f'{x/scale:.10f}' for x in (net, pos, neg, singular*R)), f'{err:.3e}']


if __name__ == '__main__':
    writer = csv.writer(sys.stdout, lineterminator='\n')
    writer.writerow(['P', 'side', 'pct', 'distinct', 'trials', 'prime', 'balanced',
                     'repeated', 'net', 'positive', 'negative', 'target', 'max_error'])
    for endpoint in (1009, 3163, 9973, 31607, 100003):
        writer.writerows(experiment(endpoint, 99))
