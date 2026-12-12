"""Short prime shifts and the remaining within-cell covariance.

Run python -B checks/short_shifts.py or add --cells. Range Y uses
prime l in (Y,2Y] and gap 2*l. All tables are indexed by odd b//2.
"""
import csv
from math import isqrt, log, prod
import sys

import numpy as np
from numba import njit

from cancellation import trial_blocks
from determinant import scores, blocks_through, larger_blocks, predictions
from survival import primes_through


SERIES = 2*prod(1-1/(p-1)**2 for p in primes_through(1_000_000)[1:])


def ranges(P):
    X = P*P
    for degree in (6, 4, 3):
        y = int(X**(1/degree))
        while (y+1)**degree <= X:
            y += 1
        while y**degree > X:
            y -= 1
        yield y
    yield P//2


def tables(P):
    top = P*P+2*P
    prime = np.ones((top+1)//2, dtype=np.bool_)
    prime[0] = False
    for p in range(3, isqrt(top)+1, 2):
        if prime[p//2]:
            prime[p*p//2::p] = False
    small = np.array(blocks_through(isqrt(top)), dtype=np.int64)
    score = scores(top, small, *larger_blocks(top//3))
    return prime, score


@njit
def local_series(prime):
    # The singular series S(2b), including each prime divisor once.
    result = np.full(len(prime), SERIES)
    for i in range(1, len(prime)):
        if prime[i]:
            p = 2*i+1
            for j in range(i, len(prime), p):
                result[j] *= (p-1)/(p-2)
    return result


@njit
def hits(partners, shifts, sign, size):
    counts = np.zeros(size, dtype=np.int32)
    for b in partners:
        for l in shifts:
            j = b//2 + sign*(l-1)
            if 0 <= j < size:
                counts[j] += 1
    return counts


@njit
def totals(counts, n, prime, score, series, P, lam):
    values = np.zeros(3)
    core = 0
    nonzero = 0
    norm = measured = square = 0.
    for j in range(len(counts)):
        b = 2*j+1
        mass = counts[j]/n
        values[0] += prime[j]*mass
        values[1] += max(score[j], 0.)*mass
        values[2] += abs(score[j])*mass
        # A common interior independent of direction and shift range.
        if P*P <= 2*b and b < P*P-2*P:
            expected = series[j]*lam/log(b)
            core += 1
            nonzero += int(counts[j] > 0)
            norm += expected
            measured += mass
            square += (mass-expected)**2
    return values, nonzero/core, measured/norm, (square/core)**0.5/(norm/core)


@njit
def at_two(b, prime, score):
    result = np.zeros(3)
    for t in b:
        j = t//2
        result[0] += prime[j]
        result[1] += max(score[j], 0.)
        result[2] += abs(score[j])
    return result


@njit
def cell_baseline(partners, prime, score, X, width, W):
    """Project onto blocks [k*width,(k+1)*width) split modulo W.

    Only cells containing trials are needed. partners must be sorted.
    Width is a multiple of W. Counts include the entire final partial
    cell up to X, and the domain begins at b=0.
    """
    base = np.zeros(3)
    i = 0
    while i < len(partners):
        start = partners[i]//width*width
        stop = min(start+width, X)
        counts = np.zeros(W, dtype=np.int64)
        while i < len(partners) and partners[i] < stop:
            counts[partners[i] % W] += 1
            i += 1
        for a in range(1, W, 2):
            if counts[a] == 0:
                continue
            num = 0
            mp = md = me = 0.
            for b in range(start+a, stop, W):
                v = score[b//2]
                mp += prime[b//2]
                md += max(v, 0.)
                me += abs(v)
                num += 1
            base[0] += mp*counts[a]/num
            base[1] += md*counts[a]/num
            base[2] += me*counts[a]/num
    return base


def cell_model(P, W, ordinary, full):
    """Finite prediction for the baseline, in units of S(2)*R."""
    sw = 2*prod(1-1/(p-1)**2 for p in primes_through(P)[1:] if W % p == 0)
    # Subtract the excess rho(p)-1 for each p outside W. The difference
    # between gaps 2 and 2*p isolates all powers of that base, with rho.
    def adjust(values):
        return values[0]-sum((values[0]-values[p-1])/(p-1)
                             for p in primes_through(P)[1:] if W % p)
    return sw/SERIES*np.array([1., adjust(ordinary), adjust(full)])


def experiment(P, cells=False):
    prime, score = tables(P)
    series = None if cells else local_series(prime)
    for side, name in enumerate(('CP', 'PC')):
        for pct in ((99,) if cells else (90, 99)):
            b = np.concatenate([a for a, _ in trial_blocks(P, side, exponents=(pct,))])
            scale = SERIES*(1/np.log(b)).sum()
            direct = at_two(b, prime, score)/scale
            scales, ordinary, full, _ = predictions(P, b, P)
            model = np.array([np.ones(P), ordinary, full])*(scales/scale)
            if cells:
                b.sort()
                for W in (6, 30):
                    predicted = cell_model(P, W, ordinary, full)
                    # Include the same physical widths at both moduli so that
                    # the refinement by the prime 5 can be measured directly.
                    steps_per_cell = [2, 8, 32, 128, 512, 2048]
                    if W == 6:
                        steps_per_cell = sorted(steps_per_cell+[5*n for n in steps_per_cell])
                    for steps in steps_per_cell:
                        baseline = cell_baseline(b, prime, score, P*P, W*steps, W)/scale
                        yield [P, name, pct, W, W*steps, *fmt(*direct, *baseline,
                               *(direct-baseline), *predicted)]
            else:
                lam = log((200-pct)/pct)
                for y in ranges(P):
                    shifts = np.array([p for p in primes_through(2*y) if p > y], dtype=np.int64)
                    counts = hits(b, shifts, 1-2*side, len(prime))
                    means, share, ratio, rms = totals(counts, len(shifts), prime, score,
                                                      series, P, lam)
                    yield [P, name, pct, y, len(shifts),
                           *fmt(*direct, *(means/scale), share, ratio, rms,
                                *model[:, shifts-1].mean(axis=1))]
                    del counts


def fmt(*numbers):
    return [f'{x:.10f}' for x in numbers]


if __name__ == '__main__':
    cells = sys.argv[1:] == ['--cells']
    writer = csv.writer(sys.stdout, lineterminator='\n')
    writer.writerow(['P', 'side', 'pct'] + (['W', 'width'] if cells else ['Y', 'primes']) +
                    ['M2', 'D2', 'E2'] + (['Mbase', 'Dbase', 'Ebase', 'Mcov', 'Dcov', 'Ecov']
                    if cells else ['Mavg', 'Davg', 'Eavg', 'nonzero', 'mass_ratio', 'relative_rms'])
                    + ['Mmodel', 'Dmodel', 'Emodel'])
    for endpoint in (1009, 3163, 9973):
        writer.writerows(experiment(endpoint, cells))
