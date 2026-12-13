"""Prime order coset covariances and short interval tests at phase zero."""
import csv
from math import isqrt
import sys

import numpy as np

from common_heights import heights
from mobius_squares import archived
from phase_zero import centered, lists
from scalar_ratios import powers
from single_twist import mobius


def prime_orders(n):
    k = 2
    while k*k <= n:
        if n % k == 0:
            yield k
            while n % k == 0:
                n //= k
        k += 1
    if n > 1:
        yield n


def group(values, k):
    """Sum a vector indexed by discrete log over the k fibres."""
    return values.reshape(-1, k).sum(axis=0)


def parts(A, band, k):
    """Contributions outside the kernel, both by coset and by kernel shift."""
    L = len(A)//k
    a, s = group(A, k), group(band, k)
    x = A.reshape(L, k)[:, 1:] - a[1:].mean()/L
    y = band.reshape(L, k)[:, 1:] - s[1:].mean()/L
    shifts = np.array([np.sum(x*np.roll(y, -j, axis=0)) for j in range(L)])
    terms = centered(a[1:])*centered(s[1:])/L
    return a, s, terms, shifts


def interval_counts(log, k, X):
    """Numbers of ordered pairs in [1,X]^2, by the coset of their ratio."""
    counts = np.bincount(log[1:X+1] % k, minlength=k)
    pairs = np.fft.ifft(abs(np.fft.fft(counts))**2).real
    np.testing.assert_allclose(pairs, pairs.round(), atol=1e-8)
    return pairs.round().astype(np.int64)


def witnesses(K, p, k, s, log):
    """Autocorrelation of a short interval after subtracting a random translate."""
    J, n, L = isqrt(p)//2, p//2, (p//2)//k
    mu = mobius(J)
    y = centered(s[1:])
    counts = np.zeros_like(s)
    for d in range(1, J+1):
        if not mu[d]:
            continue
        a = interval_counts(log, k, J//d)
        b = interval_counts(log, k, K//d)
        counts += mu[d]*(a-b)
        large, small = (v[1:] @ y/(n*L) for v in (a, b))
        yield (d, int(mu[d]), J//d, K//d, large, small, mu[d]*(large-small))
    np.testing.assert_array_equal(counts, s)


def tables(K, C, orbit=None):
    p, n = len(C), len(C)//2
    if orbit is None:
        orbit = powers(p)
    g = orbit[:n]
    E, B, orders, log = lists(K, C, orbit)
    A = C[g]+C[-g]
    height = heights(p)[g]
    band = (K < height) & (height <= isqrt(p)//2)
    for k in prime_orders(n):
        L = n//k
        a, s, terms, shifts = parts(A, band, k)
        u, v = centered(E[orders == k]), centered(B[orders == k])
        cov = terms.sum()
        np.testing.assert_allclose([u@v/n, shifts.mean()], cov, atol=1e-16)
        np.testing.assert_allclose(shifts, shifts[-np.arange(L)], atol=1e-16)
        abs_terms = np.sort(abs(terms))[::-1]
        mass = abs_terms.sum()
        half = int(np.searchsorted(abs_terms.cumsum(), mass/2))+1 if mass else 0
        y = centered(s[1:])
        variance = y@y/(n*L)
        r = (int(s[1:].sum()) % (k-1))/(k-1)
        floor = (k-1)*r*(1-r)/(n*L)
        witness = list(witnesses(K, p, k, s, log))
        np.testing.assert_allclose([v@v/n**2, sum(z[-1] for z in witness)],
                                   variance, atol=1e-14)
        prefix = (K, p, k, L)
        yield "summary", (*prefix, a[0], s[0], a[1:].mean(), s[1:].mean(), cov,
                          mass, half, shifts[0]/L, shifts[1:].sum()/L, witness[0][4],
                          variance, floor)
        for j, value in enumerate(shifts):
            yield "shifts", (*prefix, j, min(int(g[j*k]), p-int(g[j*k])),
                             int(height[j*k]), value, value/L)
        # Subtracting the identity shift kills the full and empty cosets.
        delta = (A.reshape(L, k)[:, 1:] *
                 (s[1:]/L-band.reshape(L, k)[:, 1:])).sum(axis=0)
        np.testing.assert_allclose(delta.sum(), cov-shifts[0], atol=1e-16)
        for r in np.unique(s[1:]):
            mask = s[1:] == r
            yield "occupancy", (*prefix, r, mask.sum(), a[1:][mask].mean(),
                                terms[mask].sum(), abs(terms[mask]).sum(),
                                delta[mask].sum(), abs(delta[mask]).sum())
        for row in witness:
            yield "intervals", (*prefix, *row)


HEADERS = {
    "summary": ("kernel_A,kernel_S,mean_A,mean_S,covariance,absolute,cosets_for_half,"
                "identity,other_shifts,interval_J,weighted_intervals,integer_floor"),
    "occupancy": "occupancy,count,mean_A,contribution,absolute,delta,absolute_delta",
    "shifts": "j,representative,height,correlation,contribution",
    "intervals": "d,mu,large_cutoff,small_cutoff,large,small,signed",
}


def output(mode, writer):
    writer.writerow(("K,p,k,L,"+HEADERS[mode]).split(","))
    for K, C in archived():
        for key, row in tables(K, C):
            if key == mode:
                writer.writerow([f"{z:.14g}" if isinstance(z, (float, np.floating))
                                 else z for z in row])


if __name__ == "__main__":
    output(sys.argv[1] if len(sys.argv) > 1 else "summary", csv.writer(sys.stdout, lineterminator="\n"))
