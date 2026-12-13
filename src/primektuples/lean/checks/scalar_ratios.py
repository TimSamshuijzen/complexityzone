"""Scalar pairs on each denominator line, with and without a gap average.

Run python -B checks/scalar_ratios.py from the Lean directory.
"""
import csv
from math import gcd
import sys

import numpy as np

from gap_averages import directions
from kloosterman_boxes import trace
from rectangle_overlaps import rectangles
from selected_rectangles import next_prime


def powers(p):
    """Enumerate the units of a prime field in cyclic order."""
    for g in range(2, p):
        orbit = [1]
        while (x := orbit[-1]*g % p) != 1:
            orbit.append(x)
            if len(orbit) >= p:
                raise ValueError("expected an odd prime")
        if len(orbit) == p-1:
            return np.array(orbit)
    raise ValueError("expected an odd prime")


def heights(js):
    """Use rational reduction before passage to the field."""
    a = np.asarray(js)
    return np.maximum.outer(a, a)//np.gcd.outer(a, a)


def features(p, K, u, v, f, t):
    x = np.arange(K, 2*K)
    corner = (u*x[:, None]+v*x) % p
    return rectangles(f[t[:, None, None]*corner % p]).reshape(len(t), -1)


def fixed(K, h=2, L=3):
    """Return N and per-triple diagonal, signed off, low signed, low absolute."""
    p = next_prime(K**4)
    if K < 3 or h % p == 0 or L < 1:
        raise ValueError("use a nonempty sample, a unit gap and positive height")
    f = trace(p)
    n = 0
    sums = np.zeros(4)
    for u, v, js in directions(p, K):
        B = features(p, K, u, v, f, (h % p)*np.array(js) % p)
        D = B @ B.T
        m = heights(js)
        low = D[(m > 1) & (m <= L)]
        sums += (D.trace(), D[m > 1].sum(), low.sum(), np.abs(low).sum())
        n += len(js)
    return n, sums*(4/K**4/n)


def line_fft(B, indices):
    """Sum scalar translates and compute the circular autocorrelation.

    Rows are in multiplicative order. Return the diagonal and off-diagonal
    for each gap and the mean product at every ratio, before scaling by w.
    """
    n = len(B)
    mask = np.bincount(indices, minlength=n)
    window = np.fft.rfft(mask).conj()
    diag = np.fft.irfft(window*np.fft.rfft(np.sum(B*B, axis=1)), n=n)
    freq = np.fft.rfft(B, axis=0)
    corr = np.fft.irfft(np.sum(abs(freq)**2, axis=1), n=n)/n
    grouped = np.fft.irfft(window[:, None]*freq, n=n, axis=0)
    return diag, np.sum(grouped**2, axis=1)-diag, corr


def all_gaps(K):
    """Return diagonal and off-diagonal in field order, and the sum of
    absolute pair means. Each output uses denominator N.
    """
    if K < 3:
        raise ValueError("empty sample")
    p = next_prime(K**4)
    f = trace(p)
    t = powers(p)
    log = np.zeros(p, dtype=int)
    log[t] = np.arange(p-1)
    n = 0
    sums = np.zeros((2, p-1))
    absolute = 0.
    for u, v, js in directions(p, K):
        ix = log[js]
        diag, off, corr = line_fft(features(p, K, u, v, f, t), ix)
        sums += (diag, off)
        ratios = np.subtract.outer(ix, ix) % (p-1)
        absolute += np.abs(corr[ratios[ratios != 0]]).sum()
        n += len(js)
    scale = 4/K**4/n
    return sums[:, log[1:]]*scale, absolute*scale


def profile(K, complete):
    p = next_prime(K**4)
    n, values = fixed(K)
    extra = [""]*4
    if complete:
        (diag, off), abs_mean = all_gaps(K)
        np.testing.assert_allclose([diag[1], off[1]], values[:2], atol=1e-11)
        extra = [f"{v:.12g}" for v in
                 (diag.mean(), off.mean(), abs_mean, np.sqrt(np.mean(off**2)))]
    return [K, p, n, *(f"{v:.12g}" for v in values), *extra]


if __name__ == "__main__":
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(["K", "p", "N", "diag_2", "off_2", "height_le_3_off_2",
                     "height_le_3_abs_2", "mean_diag", "mean_off",
                     "sum_abs_pair_means", "rms_off"])
    for K in range(3, 11):
        writer.writerow(profile(K, K <= 7))
