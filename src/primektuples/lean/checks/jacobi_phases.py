"""Integer powers of the Jacobi phase, with the original coefficients.

Run python -B checks/jacobi_phases.py. The phase always uses h = +/-2.
The twist u acts on the product character, independently of the power.
"""
import csv
from math import prod, sqrt
import sys

import numpy as np
from numba import njit

from cancellation import trial_blocks
from equal_conductor import weights
from short_shifts import fmt, tables
from survival import primes_through


POWERS = tuple(range(-3, 6))
EXTRAS = (0, 1, 2, 4, 8)


def chars(p):
    """Multiplicative characters, indexed by exponents at a generator."""
    n = p-1
    root = next(r for r in range(1, p) if len({pow(r, j, p) for j in range(n)}) == n)
    table = np.zeros((n, p), dtype=complex)
    table[:, [pow(root, j, p) for j in range(n)]] = np.exp(
        (2j*np.pi/n)*(np.outer(np.arange(n), np.arange(n)) % n))
    return table


def local(p, h, powers=POWERS):
    """Inverse transforms of the normalized, shifted Jacobi sums."""
    if h % p == 0:
        raise ValueError('h must be a unit')
    n = p-1
    chi = chars(p)
    j = chi @ chi[:, (np.arange(p)+h) % p].T
    i, k = np.indices(j.shape)
    keep = (i != 0) & (k != 0) & (((i+k) % n == 0) if p == 3 else ((i+k) % n != 0))
    scale = 1. if p == 3 else sqrt(p)
    z = j[keep]/scale
    np.testing.assert_allclose(abs(z), 1., atol=1e-12, rtol=0.)
    kernel = np.zeros((p, p, len(powers)))
    for slot, power in enumerate(powers):
        m = np.zeros_like(j)
        m[keep] = scale*z**power
        val = chi.conj().T @ m @ chi.conj()/n**2
        if np.max(abs(val.imag)) > 1e-11:
            raise ArithmeticError('conjugate pairs must give a real transform')
        kernel[:, :, slot] = val.real
    return kernel


def make_local(primes, h):
    n = int(primes[-1])
    out = np.zeros((len(primes), n, n, len(POWERS)))
    for i, p in enumerate(primes):
        p = int(p)
        out[i, :p, :p] = local(p, h)
    return out


@njit
def reduce_to_units(values, primes, inverse, first):
    """For each input, the number of initial primes it remains a unit at."""
    valid = np.empty(len(values), dtype=np.int64)
    residues = np.empty((len(values), len(primes)), dtype=np.int16)
    keep = np.empty(len(values), dtype=np.int64)
    count = 0
    for i, t in enumerate(values):
        limit = len(primes)
        for j, p in enumerate(primes):
            a = (t*inverse[j]) % p
            if a == 0:
                limit = j
                break
            residues[count, j] = a
        if limit >= first:
            keep[count] = i
            valid[count] = limit
            count += 1
    return residues[:count], valid[:count], keep[:count]


@njit
def moments(c, b, values, primes, inverse, first, loc, save):
    """Real sums over unit pairs. All powers use the same coefficient."""
    xr, nx, _ = reduce_to_units(c, primes, inverse, first)
    yr, ny, selected = reduce_to_units(b, primes, inverse, first)
    modes = loc.shape[-1]
    result = np.zeros((len(primes), 3, modes))
    accum = np.ones(modes)
    for i in range(len(xr)):
        for j in range(len(yr)):
            accum[:] = 1.
            for k in range(min(nx[i], ny[j])):
                for m in range(modes):
                    accum[m] *= loc[k, xr[i, k], yr[j, k], m]
                if save[k]:
                    for test in range(3):
                        coeff = values[selected[j], test]
                        if coeff:
                            for m in range(modes):
                                result[k, test, m] += coeff*accum[m]
    return result


def experiment(P):
    X = P*P
    ps = primes_through(100)[1:]
    first = next(i for i in range(1, len(ps)) if 2*prod(ps[:i]) >= X)
    prime, score = tables(P)
    idx = np.flatnonzero(prime[:X//2] | (score[:X//2] != 0))
    b = 2*idx+1
    values = np.column_stack((prime[idx], np.maximum(score[idx], 0.), np.abs(score[idx])))
    for side, name in enumerate(('CP', 'PC')):
        h = 2-4*side
        c = np.concatenate([t for t, _ in trial_blocks(P, side, exponents=(99,))])-h
        for u in (1, 31, 97):
            # For the earlier comparison u=31, stop before 31 enters W.
            extras = [j for j in EXTRAS if u == 1 or ps[first+j-1] < u]
            primes = np.array(ps[:first+max(extras)], dtype=np.int64)
            inv = np.array([pow(u, -1, int(p)) for p in primes], dtype=np.int64)
            save = np.zeros(len(primes), dtype=np.bool_)
            save[first-1+np.array(extras)] = True
            results = moments(c, b, values, primes, inv, first, make_local(primes, h), save)
            for i in np.flatnonzero(save):
                W = 2*prod(int(p) for p in primes[:i+1])
                for test, v in zip('MDE', results[i]):
                    yield [P, name, 99, h, u, test, i-first+1, primes[i], W,
                           *fmt(W/X, weights(primes[:i+1])[2], *v)]


if __name__ == '__main__':
    writer = csv.writer(sys.stdout, lineterminator='\n')
    writer.writerow(['P', 'side', 'pct', 'h', 'u', 'test', 'extra', 'last', 'W', 'ratio',
                     'weight'] + ['m'+str(r) for r in POWERS])
    for endpoint in (173, 179, 709, 719):
        writer.writerows(experiment(endpoint))
