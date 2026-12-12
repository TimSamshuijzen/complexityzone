"""Individual even determinant counts for the original mixed trials.

Run python -B checks/determinant.py from the Lean directory. Each row
summarizes a set of gaps. Predictions use only sizes of original partners
and the prime divisors of each gap.
"""
import csv
from math import isqrt, log, prod
import sys

import numpy as np
from numba import njit

from cancellation import trial_blocks
from survival import primes_through
from two_block import TERMS, blocks_through, moments
from two_block_shifts import larger_blocks, shifts


@njit
def scores(top, smaller, larger, bases):
    """Odd n indexed by n//2. Negative marks a higher power on either side."""
    table = np.zeros((top+1)//2)
    for d, p in smaller:
        start = np.searchsorted(larger, d, side='right')
        stop = np.searchsorted(larger, top//d, side='right')
        for i in range(start, stop):
            s = larger[i]
            if p != bases[i]:
                sign = 1 if d == p and s == bases[i] else -1
                table[d*s//2] = sign*2*log(d)/log(d*s)
    return table


@njit
def correlations(partners, table, count, side):
    """Product of distinct primes and all two-block scores, by gap."""
    ordinary = np.zeros(count)
    total = np.zeros(count)
    for b in partners:
        start = b//2
        if side == 0:
            for i in range(count):
                v = table[start+i]
                ordinary[i] += max(v, 0.)
                total[i] += abs(v)
        else:
            for i in range(min(count, start+1)):
                v = table[start-i]
                ordinary[i] += max(v, 0.)
                total[i] += abs(v)
    return ordinary, total


def predictions(P, partners, count):
    """Return S(h)*R, the ordinary and full size models, and 3 | h."""
    pairs = blocks_through(P)
    squares = np.array([d*d for d, _ in pairs], dtype=np.int64)
    hist = moments(partners, squares, log(P), TERMS)
    R = (1/np.log(partners)).sum()
    terms = np.zeros((P+1, 2))
    for (d, p), coeff in zip(pairs, hist):
        value = np.polynomial.polynomial.polyval(log(d)/log(P), coeff)
        terms[p, int(d != p)] += 2*log(d)*(p-1)/((p-2)*d)*value/R
    singular = 2*prod(1-1/(p-1)**2 for p in primes_through(1_000_000)[1:])
    scale = np.full(count, singular*R)
    model = np.tile(terms.sum(axis=0), (count, 1))
    # h = 2*(index+1). Every prime divisor contributes only once.
    for p in primes_through(count)[1:]:
        scale[p-1::p] *= (p-1)/(p-2)
        if p <= P:
            model[p-1::p] -= terms[p]
    return scale, model[:, 0], model.sum(axis=1), np.arange(1, count+1) % 3 == 0


def experiment(P):
    W, m, series_W = shifts(P)
    count = 1+m*W//2
    top = P*P-1+2*(count-1)
    small = np.array(blocks_through(isqrt(top)), dtype=np.int64)
    table = scores(top, small, *larger_blocks(top//3))
    gaps = np.arange(1, count+1)*2
    # h = 2*l in the upper half, with prime l > P. The model omits
    # exactly the same smaller blocks as it does at the original gap.
    prime_half = np.zeros(count, dtype=bool)
    prime_half[np.array(primes_through(count), dtype=np.int64)-1] = True
    prime_half &= (gaps > count) & (gaps > 2*P)
    for side, name in enumerate(('CP', 'PC')):
        b = np.concatenate([v for v, _ in trial_blocks(P, side, exponents=(99,))])
        scale, model, full_model, three = predictions(P, b, count)
        ordinary, total = correlations(b, table, count, side)
        for label, mask in [('all', gaps > 0), ('multiple3', three), ('other', ~three),
                            ('shift', (gaps > 2) & (gaps % W == 2 % W)),
                            ('prime_half', prime_half),
                            *((str(h), gaps == h) for h in (2, 4, 6, 10, 14, 30, 210) if h <= gaps[-1])]:
            if not mask.any():
                continue
            # Normalize each gap separately before averaging.
            predicted, got = model[mask], ordinary[mask]/scale[mask]
            all_pred, all_got = full_model[mask], total[mask]/scale[mask]
            if label == 'shift':
                # For comparison with the earlier experiment use S_W instead.
                base = (1/np.log(b)).sum()*series_W
                previous = [ordinary[mask].mean()/base, total[mask].mean()/base]
            else:
                previous = []
            values = [predicted.mean(), got.mean(), all_pred.mean(), all_got.mean(),
                      np.abs(got-model[0]).mean(), np.abs(got-predicted).mean(),
                      np.abs(all_got-full_model[0]).mean(), np.abs(all_got-all_pred).mean(),
                      np.quantile(np.abs(all_got-all_pred), .95)]
            yield [P, name, 99, label, gaps[-1], int(mask.sum()),
                   *(f'{x:.10f}' for x in values),
                   *(f'{x:.10f}' for x in previous), *(['', ''] if not previous else [])]


if __name__ == '__main__':
    writer = csv.writer(sys.stdout, lineterminator='\n')
    writer.writerow(['P', 'side', 'pct', 'gaps', 'max_gap', 'count',
                     'ordinary_model', 'ordinary', 'full_model', 'full',
                     'ordinary_mae_base', 'ordinary_mae', 'full_mae_base', 'full_mae',
                     'full_p95', 'shift_ordinary', 'shift_full'])
    for endpoint in (1009, 3163, 9973):
        writer.writerows(experiment(endpoint))
