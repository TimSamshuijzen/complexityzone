"""Average the two-block score over the primorial shifts in TWO_BLOCK.md.

Enumerate each possible product d*q once, then count its occurrences
by a pair of binary searches among the original trial partners.
"""
import csv
from math import isqrt, log
import sys

import numpy as np

from cancellation import trial_blocks
from survival import primes_through
from two_block import TERMS, blocks_through, estimate, moments


def shifts(P):
    W, singular = 1, 1.
    for p in primes_through(int(2*log(P))):
        if W*p > 2*log(P):
            break
        W *= p
        singular *= 2 if p == 2 else 1-1/(p-1)**2
    m = int(P**1.2/W)
    while ((m+1)*W)**5 <= P**6:
        m += 1
    while (m*W)**5 > P**6:
        m -= 1
    return W, m, singular


def larger_blocks(limit):
    """Odd prime powers q <= limit with their prime bases."""
    prime = np.ones((limit+1)//2, dtype=bool)
    prime[0] = False
    powers = []
    for p in range(3, isqrt(limit)+1, 2):
        if prime[p//2]:
            prime[p*p//2::p] = False
            q = p*p
            while q <= limit:
                powers.append((q, p))
                q *= p
    for q, _ in powers:
        prime[q//2] = True
    values = np.flatnonzero(prime)*2+1
    bases = values.copy()
    for q, p in powers:
        bases[np.searchsorted(values, q)] = p
    return values, bases


def shifted_scores(P, partners, side, W, m, blocks):
    """Total scores indexed by whether d and q are higher powers."""
    top = P*P-1 + (m*W if side == 0 else 0)
    values, bases = blocks
    classes = [np.sort(partners[partners % W == r]) for r in range(W)]
    ans = np.zeros((2, 2))
    for d, p in blocks_through(isqrt(top)):
        i, j = np.searchsorted(values, [d+1, top//d+1])
        q, base = values[i:j], bases[i:j]
        # d and q must use distinct primes so that both are whole blocks.
        for residue in range(1, W, 2):
            select = (base != p) & (q % W == residue)
            products = d*q[select]
            trials = classes[d*residue % W]
            # Inclusive bounds in the class of the shifted product.
            lo, hi = (-m*W, -W) if side == 0 else (W, m*W)
            counts = (np.searchsorted(trials, products+hi, side='right')
                      - np.searchsorted(trials, products+lo))
            scores = counts*(2*log(d))/np.log(products)
            repeated = q[select] != base[select]
            ans[int(d != p), 0] += scores[~repeated].sum()
            ans[int(d != p), 1] += scores[repeated].sum()
    return ans


def experiment(P):
    W, m, singular = shifts(P)
    blocks = larger_blocks((P*P-1+m*W)//3)
    pairs = blocks_through(P)
    squares = np.array([d*d for d, _ in pairs], dtype=np.int64)
    for side, name in enumerate(('CP', 'PC')):
        b = np.concatenate([v for v, _ in trial_blocks(P, side, exponents=(99,))])
        R = (1/np.log(b)).sum()
        hist = moments(b, squares, log(P), TERMS)
        model = estimate(P, pairs, hist, W).sum(axis=1)/R
        got = shifted_scores(P, b, side, W, m, blocks)/(m*singular*R)
        yield [P, name, 99, W, m, len(b), f'{R:.10f}',
               *(f'{x:.10f}' for x in (*model, got[0, 0], got[1, 0], got[:, 1].sum()))]


if __name__ == '__main__':
    writer = csv.writer(sys.stdout, lineterminator='\n')
    writer.writerow(['P', 'side', 'pct', 'W', 'm', 'trials', 'R', 'model_prime',
                     'model_power', 'distinct_primes', 'power_d_prime_q', 'power_q'])
    for endpoint in (1009, 3163, 9973):
        writer.writerows(experiment(endpoint))
