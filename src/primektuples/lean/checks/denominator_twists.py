"""Two character indices for the gap and the product-preserving change of denominators."""
import csv
import sys

import numpy as np

from constant_direction import radial
from even_ratios import triangular_bounds
from fixed_triangles import sample
from gap_averages import denominators
from kloosterman_boxes import slopes, trace
from scalar_ratios import powers
from selected_rectangles import next_prime


def allowed(p, K, u, v):
    x = np.arange(K, 2*K)
    labels = (u*x[:, None]+v*x) % p
    return bool(labels.all() and np.unique(labels).size == K*K)


def torus(p, K, orbit, B):
    """F[i,j] is the squared constant-direction sum at the two grid coefficients."""
    f = trace(p)
    q = p-1
    i = np.arange(q)
    F = np.zeros((q, q))
    # Work on one multiplicative line at a time. Transposition exchanges i and j.
    for j in range(q//2+1):
        v = int(orbit[j])
        if allowed(p, K, 1, v):
            values = radial(p, K, 1, v, f, B, orbit).sum(axis=1)**2
            F[i, (i+j) % q] = values
            F[(i+j) % q, i] = values
    return F


def support(p, K, orbit):
    """Discrete logs of the undilated coefficients for each ordered denominator pair."""
    index = np.empty(p, dtype=int)
    index[orbit] = np.arange(p-1)
    pairs = list(denominators(p, K))
    labels = [slopes(p, d, e, 1, h=1) for d, e in pairs]
    if not labels or not all(allowed(p, K, u, v) for u, v in labels):
        raise ValueError("use a nonempty sample with injective nonzero grids")
    return index[np.array(labels)]


def transform(F, logs):
    """Return even-even joint coefficients, values, and the denominator fourth moment."""
    q = len(F)
    n = q//2
    if F.shape != (q, q) or q % 2 or not len(logs):
        raise ValueError("need a square of even side and nonempty support")
    counts = np.zeros_like(F, dtype=float)
    np.add.at(counts, tuple(logs.T), 1/len(logs))
    M = np.fft.ifft2(counts)*q**2
    source = np.fft.fft2(F)*M/q**2
    i = np.arange(n)
    k = (i[:, None]-i) % q
    l = (i[:, None]+i) % q
    H = source[k, l]+source[(k+n) % q, (l+n) % q]
    T = np.fft.ifft2(H)*n**2
    np.testing.assert_allclose(T.imag, 0, atol=1e-14)
    origin = (F[tuple(logs.T)]+F[tuple((logs.T+n) % q)])/2
    np.testing.assert_allclose(T.real[0, 0], origin.mean(), atol=1e-14)
    return H, T.real, np.sum(abs(M)**4)


def packet_stats(H):
    """Compare full columns and half-length windows with absolute mass in each column."""
    n = len(H)
    sums = H.sum(axis=0)
    prefix = np.cumsum(H, axis=0)
    windows = prefix-np.roll(prefix, n//2, axis=0)
    windows[:n//2] += sums  # Wrapped windows cross a nonzero column total.
    return np.array([np.sum(abs(H)), np.sum(abs(sums)), abs(sums[0]),
                     np.max(abs(sums[1:])), np.max(abs(windows))])


def profile(K):
    if K < 4:
        raise ValueError("need a nonempty active sample")
    p, B = next_prime(K**4), sample(K)[0]
    orbit = powers(p)
    logs = support(p, K, orbit)
    F = torus(p, K, orbit, B)
    H, T, fourth = transform(F, logs)
    np.testing.assert_allclose(T[0, 0], np.mean(F[tuple(logs.T)]), atol=1e-14)
    n = len(T)
    length = (n+K-1)//K
    np.testing.assert_allclose(T[:, (-np.arange(n)) % n], T, atol=1e-14)
    np.testing.assert_allclose(H.sum(axis=1), np.fft.fft(T[:, 0])/n, atol=1e-14)
    upper = triangular_bounds(np.maximum(T, 0), length)
    # Choose the generator by the actual gap test at a=1, then keep it fixed.
    best = upper[np.argmin(upper[:, 0])]
    coeff = np.fft.fft(best)/n
    values = (F.mean(), T[0, 0], T[:, 0].mean(), T[0].mean(), T.mean(),
              T.mean(axis=1).max(), T.mean(axis=0).max(), *packet_stats(H),
              fourth, np.sum(abs(H)**4)**0.25, best[0], best.mean(),
              np.max(abs(coeff[1:])), np.sum(abs(coeff[1:])))
    return [K, p, len(logs), n, length, *(f"{x:.12g}" for x in values)]


if __name__ == "__main__":
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(["K", "p", "denominators", "even", "length", "torus_mean",
                     "fixed", "gap_mean", "product_mean", "joint_mean",
                     "max_product_mean", "max_gap_mean", "joint_absolute",
                     "columns_absolute", "zero_column", "max_nonzero_column",
                     "max_half_column", "multiplier_fourth", "joint_norm4",
                     "best_bound", "bound_mean", "bound_max_nonzero", "bound_abs_nonzero"])
    for K in range(4, 7):
        writer.writerow(profile(K))
