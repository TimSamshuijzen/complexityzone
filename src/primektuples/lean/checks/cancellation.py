"""Selberg weights on mixed trials. Run from the Lean directory with
    python -B checks/cancellation.py
The previous mixed.csv supplies the count of prime partners only at the
final subtraction. The weights and the small-prime sums never use it.
"""
import csv
from bisect import bisect_left, bisect_right
from math import fsum, prod
from pathlib import Path
import sys

import numpy as np

from mixed import PCT
from survival import primes_through


def levels(P):
    """Integer floors of X**(1/8), X**(2/9), X=P**2."""
    def root(n, k):
        a, b = 1, P
        while a+1 < b:
            m = (a+b)//2
            if m**k <= n:
                a = m
            else:
                b = m
        return a
    return root(P, 4), root(P**4, 9)


def basis(level):
    """Odd squarefree indices d, represented by their sets of primes."""
    indices = {1: ()}
    for p in primes_through(level)[1:]:
        indices.update({d*p: ps+(p,) for d, ps in indices.items() if d*p <= level})
    return indices


def kernel(indices):
    """Return J and coefficients of U(b) expanded in indicators d | b."""
    h = {d: 1/prod(p-2 for p in ps) for d, ps in indices.items()}
    J = fsum(h.values())
    coeff = {d: prod(1-p for p in ps)*fsum(v for n, v in h.items() if n % d == 0)/J
             for d, ps in indices.items()}
    return J, coeff


def rough_mean(indices, y):
    """Independent model E[U(b) 1_{no odd prime <= y divides b}]."""
    v = prod(1-1/(p-1) for p in primes_through(y)[1:])
    h = {d: 1/prod(p-2 for p in ps) for d, ps in indices.items()}
    return v*fsum(h[d] for d, ps in indices.items() if not ps or ps[-1] <= y)/fsum(h.values())


def trial_blocks(P, side, block=300_000, exponents=PCT):
    """Generate b from c=pq, p<=q. Side 0 is CP, side 1 is PC.

    Each rank counts exponents for which c is a trial. The upper endpoint
    for the last member is the first prime square whose base r has
    r**k >= p**100, capped at P**2. No floating point cutoff is used.
    """
    primes = primes_through(P)
    powers = [[r**k for r in primes] for k in exponents]
    ranges = []
    offset = 2 if side == 0 else 0
    for p in primes[2:-1]:
        t = p**100
        limits = [(primes[min(bisect_left(row, t), len(primes)-1)]**2-1-offset)//p
                  for row in powers]
        if limits[0] >= p:
            ranges.append((p, limits))
    if not ranges:
        return
    qs = primes_through(max(limits[0] for _, limits in ranges))
    qvalues = np.array(qs, dtype=np.int64)
    values, ranks, size = [], [], 0
    for p, limits in ranges:
        i, j = bisect_left(qs, p), bisect_right(qs, limits[0])
        q = qvalues[i:j]
        values.append(p*q + (2 if side == 0 else -2))
        ranks.append(len(exponents)-np.searchsorted(limits[::-1], q))
        size += len(q)
        if size >= block:
            yield np.concatenate(values), np.concatenate(ranks)
            values, ranks, size = [], [], 0
    if size:
        yield np.concatenate(values), np.concatenate(ranks)


def profiles(P, side, B, D):
    """Group by exponent and least prime through D. D+1 means no hit.

    Fields are trial count, reciprocal log sum, U_B, U_D, U_B², U_B U_D,
    U_D², and count of prime partners <= D. Index zero stores the dropped
    counts and reciprocal logs for b <= D. Every retained prime has weight one.
    """
    _, lo = kernel(basis(B))
    _, hi = kernel(basis(D))
    hist = np.zeros((len(PCT), D+2, 8))
    tiny = np.array(primes_through(D))
    for b, ranks in trial_blocks(P, side):
        small = b <= D
        hist[:, 0, 0] += np.bincount(ranks[small]-1, minlength=len(PCT))
        hist[:, 0, 1] += np.bincount(ranks[small]-1, 1/np.log(b[small]), minlength=len(PCT))
        hist[:, 0, 7] += np.bincount(ranks[small]-1, np.isin(b[small], tiny),
                                     minlength=len(PCT))
        b, ranks = b[~small], ranks[~small]
        first = np.full(len(b), D+1, dtype=np.int32)
        u, v = np.ones(len(b)), np.ones(len(b))
        for d in sorted(hi, reverse=True):
            if d == 1:
                continue
            hits = np.flatnonzero(b % d == 0)
            first[hits] = d  # The smallest squarefree divisor > 1 is prime.
            v[hits] += hi[d]
            if d in lo:
                u[hits] += lo[d]
        keys = (ranks-1)*(D+2)+first
        for i, weights in enumerate((None, 1/np.log(b), u, v, u*u, u*v, v*v)):
            hist[:, :, i] += np.bincount(keys, weights, minlength=len(PCT)*(D+2)).reshape(hist.shape[:2])
    return hist[::-1].cumsum(axis=0)[::-1]


def report():
    with Path(__file__).with_name('mixed.csv').open() as source:
        refs = {(int(r['P']), r['side'], int(r['pct'])): r for r in csv.DictReader(source)}
    singular = 2*prod(1-1/(p-1)**2 for p in primes_through(1_000_000)[1:])
    writer = csv.writer(sys.stdout, lineterminator='\n')
    writer.writerow(['P', 'side', 'pct', 'B', 'D', 'y', 'trials', 'prime', 'small_count',
                     'a', 'total_error', 'small', 'small_model', 'rough_composite',
                     'rough_over_D', 'intermediate', 'norm2', 'norm2_model'])
    for P in sorted({p for p, _, _ in refs}):
        B, D = levels(P)
        low, high = basis(B), basis(D)
        mean_lo, mean_hi = 1/kernel(low)[0], 1/kernel(high)[0]
        if mean_lo <= mean_hi:
            raise ValueError('require distinct Selberg levels')
        cutoffs = sorted({3, 5, 7, B, D})
        mu = {y: (rough_mean(low, y), rough_mean(high, y)) for y in cutoffs}
        for side, name in enumerate(('CP', 'PC')):
            for k, row in zip(PCT, profiles(P, side, B, D)):
                ref = refs[P, name, k]
                n, R, u, v, uu, uv, vv, _ = row[1:].sum(axis=0)
                if n+row[0, 0] != int(ref['trials']) or abs(R+row[0, 1]-float(ref['sum_invlog'])) > 1e-5:
                    raise ArithmeticError(f'trial mismatch at {P}, {name}, {k}')
                m = int(ref['mixed'])-int(row[0, 7])
                scale = float(ref['E'])*(100-k)/100
                target = singular*R
                a = (mean_lo-target/n)/(mean_lo-mean_hi)
                total = (1-a)*u+a*v
                norm = (1-a)**2*uu+2*a*(1-a)*uv+a*a*vv
                norm_model = n*(mean_hi+(1-a)**2*(mean_lo-mean_hi))
                above = row[-1, 0]-m
                for y in cutoffs:
                    count, _, x, z = row[1:y+1].sum(axis=0)[:4]
                    small = (1-a)*x+a*z
                    model = target-n*((1-a)*mu[y][0]+a*mu[y][1])
                    rough = total-small-m
                    stats = (total-target, small, model, rough, above, rough-above,
                             norm, norm_model)
                    writer.writerow([P, name, k, B, D, y, int(n), m, int(count), f'{a:.9f}',
                                     *(f'{x/scale:.9f}' for x in stats)])


if __name__ == '__main__':
    report()
