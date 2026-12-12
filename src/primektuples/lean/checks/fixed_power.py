"""Signed correlations at individual powers of primorials.

From the Lean directory run python -B checks/fixed_power.py.
A subset mask indexes the extra CRT digits, in increasing prime order.
"""
import csv
from math import prod
import sys

import numpy as np
from numba import njit

from alignment import MIN_P
from determinant_lines import domains
from prime_steps import measures, multipliers, row
from shared_prime import constants
from survival import primes_through


POWERS = ((3, 1), (5, 1), (7, 1), (5, 2))
CUTS = (5, 7, 11, 13)


def parameters(z, j, y):
    if not (3 <= z <= y and j >= 1):
        raise ValueError("require 3 <= z <= y, j >= 1")
    primes = primes_through(y)
    k = prod(r for r in primes if r <= z)**j
    a = k
    for r in primes:
        if 5 <= r <= z:
            a = a//r*(r-2)
    sizes = [a]
    coeff = [1.]
    for r in primes:
        lifts = r if r <= z else r-2
        sizes += [s*lifts for s in sizes]
        coeff += [-v/(lifts-1) for v in coeff]
    return (k, np.array(primes, dtype=np.int64), np.array(sizes, dtype=np.int64),
            np.array(coeff))


@njit
def components(pos, W, k, primes, sizes):
    """Compute each refined squared error, then its subset differences."""
    n = len(pos)
    m = len(sizes)
    pairs = np.zeros(m, dtype=np.int64)
    pairs[m-1] = n
    for i in range(n):
        for j in range(i):
            gap = pos[i]-pos[j]
            if gap % k:
                continue
            d = gap//k
            mask = 0
            for b, r in enumerate(primes):
                if d % r == 0:
                    mask |= 1 << b
            pairs[mask] += 2
    # Count pairs agreeing on at least the indicated set of digits.
    for b in range(len(primes)):
        bit = 1 << b
        for mask in range(m):
            if not (mask & bit):
                pairs[mask] += pairs[mask | bit]
    # Subtract coarser projections before dividing by the model mass.
    energy = sizes*pairs
    for b in range(len(primes)):
        bit = 1 << b
        for mask in range(m):
            if mask & bit:
                energy[mask] -= energy[mask ^ bit]
    out = energy/W
    out[0] += W-2*n
    return out


def experiment(P, side, products, pct=99, powers=POWERS, cuts=CUTS):
    h = 2-4*side
    rows = domains(P, side, pct)[0]
    rows = rows[rows[:, 0] > MIN_P]
    params = [parameters(z, j, max(cuts)) for z, j in powers]
    maxk = max(t[0] for t in params)
    limit = max(P, int(rows[:, 1].max()), maxk)
    primes = np.array(primes_through(limit), dtype=np.int64)
    prime = np.zeros(limit+1, dtype=np.bool_)
    prime[primes] = True
    kappas = multipliers(primes, products[2], maxk)
    stats = np.zeros((len(powers), len(cuts), 20))
    mass = 0.
    count = 0
    for p, last in rows:
        start, hits, W = row(p, last, h, primes, prime, products[0])
        pos = np.flatnonzero(hits)
        N = len(pos)
        mass += W
        count += N
        raw, centered, _ = measures(p, last, h, start, hits, W, primes, products, maxk)
        for i, (k, digits, sizes, coeff) in enumerate(params):
            E = components(pos, W, k, digits, sizes)
            if E.min() < -1e-8:
                raise ArithmeticError("negative projection energy")
            kap = kappas[k-1]
            obs = centered[k-1]/kap
            main = raw[k-1]/(kap*W) - 2*N + W
            terms = coeff*E
            sums = np.cumsum(terms)
            pos_sum = np.cumsum(np.maximum(terms, 0.))
            neg_sum = np.cumsum(np.maximum(-terms, 0.))
            refined = np.cumsum(E)
            # Charge each new variance once, at its largest prime.
            correction = [0.]
            for bit, r in enumerate(digits):
                prev = (1 << bit)-1
                delta = refined[2*prev+1]-refined[prev]
                beta = r-1 if r <= powers[i][0] else r-3
                correction.append(correction[-1]+delta/beta)
            for c, y in enumerate(cuts):
                if y < powers[i][0]:
                    continue
                depth = int(np.searchsorted(digits, y, side='right'))
                b = (1 << depth)-1
                charge = correction[depth]
                crt = sums[b]
                stats[i, c] += [W if len(hits) > 2*k else 0., (N-W)**2/W, E[0], E[1],
                                E[2]/2, E[3]/2, refined[b], pos_sum[b], neg_sum[b],
                                crt, abs(crt), main, abs(crt-main), obs, abs(obs),
                                abs(main-obs), abs(crt-obs), charge, crt+charge, obs+charge]
    for i, (z, j) in enumerate(powers):
        k = params[i][0]
        for c, y in enumerate(cuts):
            if y >= z:
                yield [P, ("CP", "PC")[side], pct, MIN_P, len(rows), count,
                       f"{mass:.8f}", z, j, k, y, f"{kappas[k-1]:.10f}",
                       *(f"{v/mass:.10f}" for v in stats[i, c])]


if __name__ == "__main__":
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(["P", "side", "pct", "p_above", "rows", "hits", "weight", "z",
                     "j", "k", "y", "kappa", "room", "variance", "parent", "loss2",
                     "loss3", "gain6", "refined", "positive", "negative", "crt",
                     "crt_L1", "main", "crt_main_L1", "signed", "signed_L1",
                     "centering_L1", "crt_signed_L1", "correction", "corrected_crt",
                     "corrected_signed"])
    products = constants()
    for P in (1009, 3163, 9973, 31607, 100003):
        for side in (0, 1):
            writer.writerows(experiment(P, side, products))
            sys.stdout.flush()
