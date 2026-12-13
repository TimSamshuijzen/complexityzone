"""Gap spectra and triangular reindexing. Run from the Lean directory."""
import csv
from math import gcd
import sys

import numpy as np

from gap_averages import directions
from kloosterman_boxes import trace
from scalar_ratios import features, powers
from selected_rectangles import next_prime


def triangular(L, a, c):
    """Enumerate (am,bm+cn) with a prime, c prime, a != c.

    Here n may be negative. The output separates gcd 1 and gcd a.
    """
    for m in range(1, L//a+1):
        if gcd(m, c) > 1:
            continue
        for b in range(c):
            for n in range(1+(-b*m)//c, 1+(L-b*m)//c):
                j, k = a*m, b*m+c*n
                if j != k and gcd(m, n) == 1:
                    yield j, k, gcd(j, k)


def by_gcd(B, js, log):
    """Exact gcd classes of the ordered scalar pairs, in generator order."""
    n = len(B)
    freq = np.fft.rfft(B, axis=0)
    sq = np.fft.rfft(np.sum(B*B, axis=1))
    out = np.zeros((max(js)+1, n))
    for g in range(max(js), 0, -1):
        subset = [log[j] for j in js if j % g == 0]
        if len(subset) >= 2:
            window = np.fft.rfft(np.bincount(subset, minlength=n)).conj()
            grouped = np.fft.irfft(window[:, None]*freq, n=n, axis=0)
            out[g] = (np.sum(grouped**2, axis=1) - np.fft.irfft(window*sq, n=n)
                      - out[2*g::g].sum(axis=0))
    return out


def spectrum(K):
    if K < 3:
        raise ValueError("use a nonempty sample")
    p, J = next_prime(K**4), K*K
    t = powers(p)
    log = np.zeros(p, dtype=int)
    log[t] = np.arange(p-1)
    f = trace(p)
    total = np.zeros((J+1, p-1))
    lines = []
    N = 0
    for u, v, js in directions(p, K):
        B = features(p, K, u, v, f, t)
        D = by_gcd(B, js, log)*(4/K**4)
        total[:len(D)] += D
        lines.append(D.sum(axis=0)/J)
        N += len(js)
    return total/N, np.array(lines), log


def profile(K):
    parts, lines, log = spectrum(K)
    U = parts.sum(axis=0)
    coeff = np.fft.ifft(U)
    second = np.sum(abs(coeff)**2)
    np.testing.assert_allclose(second, np.mean(U*U), atol=1e-14)
    values = (second, np.mean(lines**2), np.mean(parts[1]**2),
              np.mean(parts[2:].sum(axis=0)**2), abs(coeff[0])**2,
              max(abs(coeff[1:])), U[log[2]])
    return [K, len(U)+1, *(f"{v:.12g}" for v in values)]


if __name__ == "__main__":
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(["K", "p", "energy", "line_energy", "primitive_energy",
                     "gcd_ge_2_energy", "trivial_energy", "max_nontrivial", "off_2"])
    for K in range(3, 7):
        writer.writerow(profile(K))
