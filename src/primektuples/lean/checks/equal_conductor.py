"""Equal primitive conductors for mixed trials, by direct local kernels.

Run python -B checks/equal_conductor.py from the Lean directory.
Each row is a raw count. Both c and b are restricted to [0,X), and
c must be a unit modulo W. 'equal' includes all gcd classes of b.
"""
import csv
from math import prod
import sys

import numpy as np
from numba import njit

from cancellation import trial_blocks
from short_shifts import fmt, tables
from survival import primes_through


def endpoints(X, extra=2):
    primes = primes_through(100)
    for i in range(1, len(primes)-extra+1):
        if prod(primes[:i]) >= X:
            return np.array(primes[1:i+extra], dtype=np.int64), i-1
    raise ValueError('extend the prime list')


def kernels(primes, h):
    """Three real matrices per odd prime. Rows are c and columns are b."""
    size = int(primes[-1])
    out = np.zeros((len(primes), size, size, 3))
    for j, p in enumerate(primes):
        if h % p == 0:
            raise ValueError('the shift must be nonzero at every odd prime')
        n = int(p)-1
        for x in range(1, p):
            out[j, x, 0, 0] = 1/n
            for y in range(1, p):
                hit = int((y-x-h) % p == 0)
                bad = int((x+h) % p == 0)+int((y-h) % p == 0)
                equal = hit + bad/n-2/n**2
                both = equal-(n-1)/n**2
                inverse = (1-n*int(x == y))/n**2
                out[j, x, y] = equal, both, inverse if p == 3 else both-inverse
    return out


def weights(primes):
    return np.array([prod(1-2/(p-1)**2 for p in primes),
                     prod(1-p/(p-1)**2 for p in primes),
                     prod(1/4 if p == 3 else 1-(p+1)/(p-1)**2 for p in primes)])


@njit
def count(c, b, values, h, primes, first, local):
    """Accumulate after each prime at or beyond the first endpoint."""
    n = len(primes)
    result = np.zeros((n-first+1, 3, 11))
    xres = np.empty(n, dtype=np.int64)
    yres = np.empty((len(b), n), dtype=np.int64)
    for k in range(len(b)):
        for j in range(n):
            yres[k, j] = b[k] % primes[j]
    for x in c:
        valid = n
        for j in range(n):
            xres[j] = x % primes[j]
            if xres[j] == 0:
                valid = j
                break
        if valid < first:
            continue
        for k in range(len(b)):
            same = b[k] == x+h
            unit = True
            u = v = w = 1.
            for j in range(valid):
                r = yres[k, j]
                if r == 0:
                    unit = False
                u *= local[j, xres[j], r, 0]
                v *= local[j, xres[j], r, 1]
                w *= local[j, xres[j], r, 2]
                if j+1 < first:
                    continue
                for t in range(3):
                    a = values[k, t]
                    if a == 0.:
                        continue
                    z = result[j+1-first, t]
                    if same:
                        z[0] += a
                        z[1] += a*unit
                        z[2] += a*u
                        z[3] += a*v
                        z[4] += a*w
                    else:
                        z[5] += a*u
                        z[6] += a*v
                        z[7] += a*w
                        z[8] += a*abs(u)
                        z[9] += a*abs(v)
                        z[10] += a*abs(w)
    return result


def experiment(P):
    X = P*P
    primes, first = endpoints(X)
    prime, score = tables(P)
    idx = np.flatnonzero(prime[:X//2] | (score[:X//2] != 0))
    b = 2*idx+1
    values = np.column_stack((prime[idx], np.maximum(score[idx], 0.), np.abs(score[idx])))
    for side, name in enumerate(('CP', 'PC')):
        sign = 1-2*side
        original = np.concatenate([t for t, _ in trial_blocks(P, side, exponents=(99,))])
        c = original-2*sign
        for h in (2*sign, 62*sign):
            totals = count(c, b, values, h, primes, first, kernels(primes, h))
            for i, block in enumerate(totals):
                ps = primes[:first+i]
                W = 2*prod(int(p) for p in ps)
                for test, row in zip('MDE', block):
                    yield [P, name, 99, h, test, i, ps[-1], W,
                           *fmt(W/X, *weights(ps), *row, *(row[2:5]+row[5:8]))]


if __name__ == '__main__':
    writer = csv.writer(sys.stdout, lineterminator='\n')
    writer.writerow(['P', 'side', 'pct', 'h', 'test', 'extra', 'last', 'W', 'ratio',
                     'equal_weight', 'both_weight', 'top_weight', 'direct', 'unit'] +
                    [t+s for s in ('_diag', '_off', '_abs_off', '') for t in ('equal', 'both', 'top')])
    for endpoint in (173, 179, 709, 719):
        writer.writerows(experiment(endpoint))
