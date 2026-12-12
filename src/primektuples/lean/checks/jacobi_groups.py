"""Two alternating prime groups, each split into cosine and i times sine."""
import csv
from math import prod
import sys

import numpy as np

from jacobi_phases import local, moments, EXTRAS
from short_shifts import fmt, tables
from cancellation import trial_blocks
from survival import primes_through


def group_kernels(primes, h):
    n = int(primes[-1])
    out = np.zeros((len(primes), n, n, 4))
    for i, p in enumerate(primes):
        p = int(p)
        plus, minus = np.moveaxis(local(p, h, (1, -1)), -1, 0)
        # One group projection is made after multiplying its phases, so
        # first accumulate the four signed powers, then mix their sums.
        out[i, :p, :p] = np.stack((plus, plus, minus, minus) if i % 2 == 0
                                   else (plus, minus, plus, minus), axis=-1)
    return out


def split(v):
    H = np.array([[1, 1, 1, 1], [1, -1, 1, -1],
                  [1, 1, -1, -1], [1, -1, -1, 1]])
    return (H @ v)/4


def experiment(P):
    X = P*P
    ps = primes_through(100)[1:]
    first = next(i for i in range(1, len(ps)) if 2*prod(ps[:i]) >= X)
    primes = np.array(ps[:first+max(EXTRAS)], dtype=np.int64)
    prime, score = tables(P)
    idx = np.flatnonzero(prime[:X//2] | (score[:X//2] != 0))
    b = 2*idx+1
    values = np.column_stack((prime[idx], np.maximum(score[idx], 0.), np.abs(score[idx])))
    save = np.zeros(len(primes), dtype=np.bool_)
    save[first-1+np.array(EXTRAS)] = True
    for side, name in enumerate(('CP', 'PC')):
        h = 2-4*side
        c = np.concatenate([t for t, _ in trial_blocks(P, side, exponents=(99,))])-h
        loc = group_kernels(primes, h)
        for u in (1, 97):
            inv = np.array([pow(u, -1, int(p)) for p in primes], dtype=np.int64)
            results = moments(c, b, values, primes, inv, first, loc, save)
            for i in np.flatnonzero(save):
                for test, v in zip('MDE', results[i]):
                    yield [P, name, 99, h, u, test, i-first+1, primes[i], *fmt(*v, *split(v))]


if __name__ == '__main__':
    writer = csv.writer(sys.stdout, lineterminator='\n')
    writer.writerow(['P', 'side', 'pct', 'h', 'u', 'test', 'extra', 'last',
                     'forward', 'reverse_B', 'reverse_A', 'reverse_both', 'CC', 'CS', 'SC', 'SS'])
    for endpoint in (173, 179):
        writer.writerows(experiment(endpoint))
