"""Whole-sample residue classes along the primorial chain, up to singletons.

Run python -B checks/accumulation.py from the Lean directory. Each row
describes the step ending at W. Counts have the common scale S*R.
"""
import csv
from math import log
import sys

import numpy as np
from numba import njit

from cancellation import trial_blocks
from short_shifts import SERIES, at_two, fmt, tables
from survival import primes_through


def chain(X):
    W = 1
    for p in primes_through(2*int(log(X))+64):
        W *= p
        yield p, W
        if W >= X:
            return
    raise ArithmeticError('increase the primorial cutoff')


@njit
def project(b, prime, score, X, W):
    """Sum the empirical means, self terms, and mean self weight."""
    if W >= X:
        direct = at_two(b, prime, score)
        return direct, direct, 1.
    counts = np.zeros(W//2, dtype=np.int32)
    diagonal = np.zeros(3)
    self_weight = 0.
    for t in b:
        r = t % W
        counts[r//2] += 1
        size = 1+(X-1-r)//W
        v = score[t//2]
        diagonal[0] += prime[t//2]/size
        diagonal[1] += max(v, 0.)/size
        diagonal[2] += abs(v)/size
        self_weight += 1/size
    base = np.zeros(3)
    for j in range(X//2):
        k = j % (W//2)
        if counts[k]:
            mass = counts[k]/(1+(X-2-2*k)//W)
            v = score[j]
            base[0] += mass*prime[j]
            base[1] += mass*max(v, 0.)
            base[2] += mass*abs(v)
    return base, diagonal, self_weight/len(b)


@njit
def model_totals(prime, score, X, factors):
    """Unnormalized weighted sums over every odd partner below X."""
    out = np.zeros(3)
    for j in range(X//2):
        w = factors[j]
        v = score[j]
        out[0] += w*prime[j]
        out[1] += w*max(v, 0.)
        out[2] += w*abs(v)
    return out


def models(prime, score, X):
    factors = np.ones(X//2)
    sw = 2.
    for p, W in chain(X):
        if p > 2:
            sw *= 1-1/(p-1)**2
            factors[p//2::p] *= (p-1)/(p-2)
        yield p, W, sw*model_totals(prime, score, X, factors)/X


@njit
def gcd_histogram(values, prime, score, X, primes, trials):
    """Mask of odd primes dividing the partner in the largest primorial."""
    hist = np.zeros((1 << len(primes), 3))
    for j in range(len(values) if trials else X//2):
        t = values[j] if trials else 2*j+1
        mask = 0
        for i in range(len(primes)):
            if t % primes[i] == 0:
                mask |= 1 << i
        if trials:
            hist[mask, 0] += 1
        else:
            v = score[j]
            hist[mask, 0] += prime[j]
            hist[mask, 1] += max(v, 0.)
            hist[mask, 2] += abs(v)
    return hist


def gcd_baselines(F, G, X, primes):
    """Keep actual gcd counts and average only over the unit classes."""
    W = 2
    phi = np.ones(1)
    for i in range(len(primes)+1):
        if i:
            p = int(primes[i-1])
            W *= p
            phi = np.concatenate([(p-1)*phi, phi])
        trials = F[:, 0].reshape(-1, 1 << i).sum(axis=0)
        scores = G.reshape(-1, 1 << i, 3).sum(axis=0)
        yield W/X*((trials/phi) @ scores)


def experiment(P):
    X = P*P
    prime, score = tables(P)
    rows = list(models(prime, score, X))
    primes = np.array([p for p, _, _ in rows if p > 2], dtype=np.int64)
    G = gcd_histogram(np.empty(0, dtype=np.int64), prime, score, X, primes, False)
    for side, name in enumerate(('CP', 'PC')):
        for pct in (90, 99):
            b = np.concatenate([t for t, _ in trial_blocks(P, side, exponents=(pct,))])
            scale = SERIES*(1/np.log(b)).sum()
            direct = at_two(b, prime, score)/scale
            previous = expected = None
            F = gcd_histogram(b, prime, score, X, primes, True)
            for (p, W, model), gcd_base in zip(rows, gcd_baselines(F, G, X, primes)):
                base, diagonal, retention = project(b, prime, score, X, W)
                base = base/scale
                predicted = model*len(b)/scale
                inc = previous-base if previous is not None else np.zeros(3)
                theory = expected-predicted if expected is not None else np.zeros(3)
                yield [P, name, pct, p, W, *fmt(log(W)/log(X), retention, *direct, *base,
                       *predicted, *inc, *theory, *(base-direct), *(diagonal/scale),
                       *(gcd_base/scale))]
                previous, expected = base, predicted


if __name__ == '__main__':
    writer = csv.writer(sys.stdout, lineterminator='\n')
    writer.writerow(['P', 'side', 'pct', 'p', 'W', 'exponent', 'self_weight'] +
                    [t+k for k in ('2', 'base', 'model', 'step', 'pred_step', 'tail', 'diag', 'gcd')
                     for t in 'MDE'])
    for endpoint in (1009, 3163, 9973):
        writer.writerows(experiment(endpoint))
