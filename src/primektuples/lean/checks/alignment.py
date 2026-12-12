"""Conditional prime and rough composite counts on b = p*n +/- 2.

Run in the Lean directory with python -B checks/alignment.py.
Keep n unrestricted before testing. Work with the exact original
prime-square windows and segment the larger integers to bound memory.
"""
import csv
from math import log, prod
import sys

from numba import njit
import numpy as np

from determinant_lines import domains
from survival import primes_through


CUTS = ((3, 17), (7, 17), (7, 43), (13, 43))
MIN_P = 43


def density(u, v):
    primes = primes_through(v)
    ordinary = prod(1-1/l for l in primes)
    def conditional(z):
        return prod(1-1/(l-1) for l in primes if 2 < l <= z)
    return conditional(u), ordinary, conditional(v)/ordinary


@njit
def masks(first, end, primes, largest):
    """Primality and smallest factor through largest. First is odd."""
    size = (end-first+1)//2
    prime = np.ones(size, dtype=np.bool_)
    least = np.full(size, largest+1, dtype=np.int16)
    if first == 1:
        prime[0] = False
    for r in primes[1:]:
        if r*r >= end:
            break
        low = max(r*r, ((first+r-1)//r)*r)
        if low % 2 == 0:
            low += r
        for i in range((low-first)//2, size, r):
            prime[i] = False
        if r <= largest:
            for i in range((low-first)//2, size, r):
                if least[i] > r:
                    least[i] = r
    return prime, least


@njit
def accumulate(first, end, gap, ranges, small, large, cuts, counts, sums):
    """The four columns are PP, PC, CP, CC in (n, b) order."""
    prime_n, least_n = small
    prime_b, least_b = large
    for i, (p, last) in enumerate(ranges):
        start = max(p, (first-gap+p-1)//p)
        stop = min(last, (end-1-gap)//p)
        if start > stop:
            continue
        for n in range(start, stop+1):
            b = p*n+gap
            x, y = 1/log(n), 1/log(b)
            sums[i, 0] += 1
            sums[i, 1] += x
            sums[i, 2] += y
            sums[i, 3] += x*y
            if n % 2 == 0:
                continue
            j, k = (n-1)//2, (b-first)//2
            col = 2*int(not prime_n[j])+int(not prime_b[k])
            for t, (u, v) in enumerate(cuts):
                if least_n[j] > u and least_b[k] > v:
                    counts[t, i, col] += 1


def tables(P, pct=99, cuts=CUTS, min_p=MIN_P, block=8_000_000):
    """Return two sets of rows, one for each orientation of the start."""
    primes = np.array(primes_through(P), dtype=np.int64)
    if primes[-1] != P or not all(2 <= u <= v <= min_p < P-1 for u, v in cuts):
        raise ValueError("use a prime endpoint and 2 <= u <= v <= min_p < P-1")
    cuts = np.asarray(cuts, dtype=np.int64)
    sizes = [domains(P, side, pct)[0] for side in (0, 1)]
    sizes = [a[a[:, 0] > min_p] for a in sizes]
    if any(len(a) == 0 for a in sizes):
        raise ValueError("no rows above min_p")
    limit = max(int(a[:, 1].max()) for a in sizes)
    small = masks(1, limit+1, primes, min_p)
    result = [(a, np.zeros((len(cuts), len(a), 4), dtype=np.int64),
               np.zeros((len(a), 4))) for a in sizes]
    for first in range(1, P*P, 2*block):
        end = min(first+2*block, P*P)
        large = masks(first, end, primes, min_p)
        for side, (a, counts, sums) in enumerate(result):
            accumulate(first, end, 2-4*side, a, small, large, cuts, counts, sums)
    return result


def models(rows, sums, u, v):
    """Product model on the full integer interval, with the factor at p."""
    vu, ordinary, series = density(u, v)
    p = rows[:, 0]
    adj = p/(p-1)
    size, inv_n, inv_b, inv_both = sums.T
    pp = series*adj*inv_both
    pr = series*ordinary*inv_n
    rp = vu*adj*inv_b
    rr = vu*ordinary*size
    return np.column_stack((pp, pr-pp, rp-pp, rr-pr-rp+pp))


def report(P, pct=99):
    for side, (rows, counts, sums) in enumerate(tables(P, pct)):
        for (u, v), actual in zip(CUTS, counts):
            model = models(rows, sums, u, v)
            pp, pc, cp, cc = (actual-model).T
            baseline = model[:, 0]
            scale = baseline.sum()
            variance = np.sum(pp**2/baseline)
            diagonal = np.sum(actual[:, 0]/baseline)
            distinct = np.sum(actual[:, 0]*(actual[:, 0]-1)/baseline
                              - 2*actual[:, 0] + baseline)
            errors = np.array([pp, pc, cp, cc, cc-pp])
            diagnostics = [*errors.sum(axis=1), *np.abs(errors).sum(axis=1),
                           np.abs(pp+pc).sum(), np.abs(pp+cp).sum(),
                           np.abs(pp+pc+cp+cc).sum(), variance, diagonal, distinct]
            yield [P, ("CP", "PC")[side], pct, MIN_P, u, v, len(rows),
                   *actual.sum(axis=0), *(f"{v:.8f}" for v in model.sum(axis=0)),
                   *(f"{z/scale:.10f}" for z in diagnostics)]


if __name__ == "__main__":
    writer = csv.writer(sys.stdout, lineterminator="\n")
    names = ("PP", "PC", "CP", "CC")
    writer.writerow(["P", "side", "pct", "p_above", "u", "v", "rows", *names,
                     *("model_"+s for s in names),
                     *(k+s for k in ("bias_", "L1_") for s in (*names, "CC_minus_PP")),
                     "L1_PR", "L1_RP", "L1_RR", "variance", "diagonal", "distinct"])
    for endpoint in (1009, 3163, 9973, 31607, 100003):
        writer.writerows(report(endpoint))
        sys.stdout.flush()
