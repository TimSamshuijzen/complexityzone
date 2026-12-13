"""Alignment of the even trace energies at the original phase, from the archived C."""
import csv
from math import isqrt, sqrt
import sys

import numpy as np

from common_heights import heights
from mobius_squares import archived
from scalar_ratios import powers
from single_twist import mobius


def spectrum(x):
    """Use one common real value on a pair of conjugate frequencies."""
    y = np.fft.fft(x)
    np.testing.assert_allclose(y.imag, 0, atol=1e-10)
    return (y.real+y.real[-np.arange(len(x))])/2


def weights(K, p, log):
    """One weight vector per divisor, including the principal character."""
    n, J = p//2, isqrt(p)//2
    mu = mobius(J)
    def squares(x):
        counts = np.bincount(log[1:x+1], minlength=n)
        return abs(np.fft.fft(counts))**2
    for d in range(1, J+1):
        yield d, int(mu[d]), squares(J//d)-squares(K//d)


def lists(K, C, orbit=None):
    """Character j has value exp(-2 pi i j/n) on the first generator."""
    p, n = len(C), len(C)//2
    if orbit is None:
        orbit = powers(p)
    g = orbit[:n]
    log = np.zeros(p, dtype=int)
    log[orbit] = np.arange(p-1) % n
    h = heights(p)[g]
    in_band = (h > K) & (h <= isqrt(p)//2)
    if not in_band.any():
        raise ValueError("the height band is empty")
    E = spectrum(C[g]+C[p-g])
    B = spectrum(in_band.astype(float))
    if E.min() < -1e-14:
        raise ValueError("negative autocorrelation spectrum")
    order = n//np.gcd(np.arange(n), n)
    np.testing.assert_allclose(B, sum(mu*w for _, mu, w in weights(K, p, log)), atol=1e-10)
    np.testing.assert_allclose(E@B/n, np.sum((C[g]+C[p-g])[in_band]), atol=1e-14)
    return E, B, order, log


def centered(x):
    return x-x.mean()


def correlation(x, y):
    a, b = centered(x), centered(y)
    scale = np.linalg.norm(a)*np.linalg.norm(b)
    return a@b/scale if scale else 0.


def classes(E, B, order):
    """Split nonprincipal covariance by order. Preserve conjugate pairs in permutations."""
    n = len(E)
    em, bm = E[1:].mean(), B[1:].mean()
    for k in np.unique(order[1:]):
        x, y = E[order == k], B[order == k]
        u, v = centered(x), centered(y)
        m = len(x)
        between = m*(x.mean()-em)*(y.mean()-bm)/n
        within = u@v/n
        variance = (u@u)*(v@v)/(n*n*(m//2-1)) if m > 2 else 0.
        yield (int(k), m, x.mean(), y.mean(), x@y/n, between, within,
               np.sum(abs(u*v))/n, sqrt(variance))


def decompose(E, B):
    """Constant contribution, forced nonprincipal mean and centered residual."""
    n = len(E)
    a, b = E[1:], B[1:]
    return E[0]*B[0]/n, a.mean()*b.sum()/n, centered(a)@centered(b)/n


def tables(K, C):
    E, B, order, log = lists(K, C)
    p, n = len(C), len(B)
    x, y = E[1:], B[1:]
    principal, flat, cov = decompose(E, B)
    by_order = [(K, p, *row) for row in classes(E, B, order)]
    between = sum(row[7] for row in by_order)
    within = sum(row[8] for row in by_order)
    rms = sqrt(sum(row[-1]**2 for row in by_order))
    band = E@B/n
    np.testing.assert_allclose([principal+flat+cov, principal+flat+between+within],
                               band, atol=1e-14)
    summary = (K, p, n, B[0]/n, E[0], x.mean(), x.std(), principal, flat, cov, band,
               abs(x*y).sum()/n, abs(centered(x)*centered(y)).sum()/n,
               correlation(x, y), between, within, rms)
    terms = []
    for d, mu, w in weights(K, p, log):
        base, mean, residual = decompose(E, mu*w)
        terms.append((K, p, d, mu, base, mean, residual, base+mean+residual))
    np.testing.assert_allclose(np.sum(np.array(terms)[:, 4:], axis=0),
                               [principal, flat, cov, band], atol=1e-14)
    return summary, by_order, terms


HEADERS = {
    "summary": ("K,p,n,density,principal_energy,mean_energy,sd_energy,principal,"
                "nonprincipal_mean,alignment,band,uncentered_abs,centered_abs,"
                "pearson,between_orders,within_orders,permutation_rms"),
    "orders": ("K,p,order,size,mean_energy,mean_weight,contribution,between,"
               "within,within_abs,permutation_rms"),
    "divisors": "K,p,d,mu,principal,nonprincipal_mean,alignment,band",
    "characters": "K,p,j,order,energy,weight,contribution,centered_contribution",
}


def rows(mode):
    for K, C in archived():
        if mode == "characters":
            E, B, order, _ = lists(K, C)
            cov = np.r_[0, centered(E[1:])*centered(B[1:])]
            for j in range(len(E)):
                yield (K, len(C), j, order[j], E[j], B[j], E[j]*B[j]/len(E), cov[j]/len(E))
        else:
            summary, orders, divisors = tables(K, C)
            yield from {"summary": [summary], "orders": orders, "divisors": divisors}[mode]


def output(mode, writer):
    writer.writerow(HEADERS[mode].split(","))
    for row in rows(mode):
        writer.writerow([f"{z:.14g}" if isinstance(z, (float, np.floating)) else z for z in row])


if __name__ == "__main__":
    output(sys.argv[1] if len(sys.argv) > 1 else "summary", csv.writer(sys.stdout, lineterminator="\n"))
