"""Distinct trial pairs with one common prime, at the original two gaps.

python -B checks/shared_prime.py
The local model uses all separations, including those ruled out at 2 or 3.
Only the three convergent constant products are truncated.
"""
import csv
from math import prod
import sys

import numpy as np
from numba import njit

from alignment import MIN_P, tables
from determinant_lines import inverse
from survival import primes_through


LIMIT = 5_000_000


def constants(limit=LIMIT):
    primes = primes_through(limit)
    single = 2*prod(1-1/(r-1)**2 for r in primes[1:])
    four = 6*prod(1-4/(r-2)**2 for r in primes[2:])
    avg = 6*prod(1-2/((r-1)*(r-2)) for r in primes[2:])
    return single, four, avg


@njit
def ratios(p, H, primes, four, avg):
    """K_p(d) and the unit-averaged K(d) at d=6,12,... below H.

    Factor d by a short sieve. For pd +/- 2 sieve 3pk +/- 1
    on k=d/6. After division through the square root there can
    be at most one remaining large prime on each side.
    """
    top = (H-1)//6
    base = four*(p-2.)**3/((p-1.)**2*(p-4.))
    local = np.full(top+1, base)
    mean = np.full(top+1, avg)
    local[0] = mean[0] = 0.
    for r in primes[2:]:
        if r > top:
            break
        for k in range(r, top+1, r):
            local[k] *= 1+1/(p-2) if r == p else 1+2/(r-4)
            mean[k] *= 1+2/(r-3)
    for sign in (-1, 1):
        left = np.ones(top+1, dtype=np.int64)
        for k in range(1, top+1):
            t = 3*p*k+sign
            while t % 2 == 0:
                t //= 2
            left[k] = t
        for r in primes[2:]:
            if r*r > 3*p*top+1:
                break
            if r == p:
                continue
            start = (-sign*inverse((3*p) % r, r)) % r
            for k in range(start, top+1, r):
                local[k] *= 1+1/(r-4)
                while left[k] % r == 0:
                    left[k] //= r
        for k in range(1, top+1):
            if left[k] > 1:
                local[k] *= 1+1/(left[k]-4)
    return local, mean


def correlations(w):
    """Autocorrelations at positive multiples of six with no wraparound."""
    n = 1 << (2*len(w)-1).bit_length()
    f = np.fft.rfft(w, n)
    return np.fft.irfft(f.real**2+f.imag**2, n)[6:len(w):6]


def predictions(p, last, h, primes, products):
    single, four, avg = products
    n = np.arange(p, last+1, dtype=float)
    w = single*(p-1)/(p-2)/(np.log(n)*np.log(p*n+h))
    W = w.sum()
    local, mean = ratios(p, len(w), primes, four, avg)
    corr = correlations(w)
    return W, 2*np.dot(local[1:], corr)/W-W, 2*np.dot(mean[1:], corr)/W-W


def report(P, products, pct=99):
    # Reuse the segmented prime counter. The 13,43 cutoffs only
    # affect the non-prime cells which are discarded here.
    primes = np.array(primes_through(P), dtype=np.int64)
    for side, (rows, counts, _) in enumerate(tables(P, pct, cuts=((13, 43),))):
        hits = counts[0, :, 0].astype(float)
        W, local, mean = np.asarray([
            predictions(int(p), int(last), 2-4*side, primes, products)
            for p, last in rows]).T
        variance = (hits-W)**2/W
        diagonal = hits/W
        distinct = hits*(hits-1)/W-2*hits+W
        diagnostics = [variance, diagonal, distinct, local, mean, distinct-local,
                       np.abs(distinct-local), np.abs(local-mean)]
        yield [P, ("CP", "PC")[side], pct, MIN_P, len(rows), int(hits.sum()),
               f"{W.sum():.8f}", *(f"{a.mean():.10f}" for a in diagnostics)]


if __name__ == "__main__":
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(["P", "side", "pct", "p_above", "rows", "hits", "weight",
                     "variance", "diagonal", "distinct", "local", "unit_avg",
                     "residual", "abs_residual", "abs_local_minus_avg"])
    products = constants()
    for endpoint in (1009, 3163, 9973, 31607, 100003):
        writer.writerows(report(endpoint, products))
        sys.stdout.flush()
