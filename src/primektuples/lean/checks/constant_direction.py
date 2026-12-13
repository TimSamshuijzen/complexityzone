"""Constant direction at the prescribed pair and its multiplicative harmonics."""
import csv
import sys

import numpy as np

from fixed_triangles import sample
from gap_averages import directions
from kloosterman_boxes import trace
from scalar_ratios import features, powers
from selected_rectangles import next_prime
from shared_cells import one_cell_matrix, one_cell_sum


def radial(p, K, u, v, f, B, orbit, T=(2, 0, 5), S=(2, 1, 7)):
    """Rows are the common field dilations. Columns are 16 z_{de,u}."""
    if not B or T[0] != S[0] or not (T[0]*T[2]*S[2]*(T[1]*S[2]-T[2]*S[1])) % p:
        raise ValueError("use a nonempty box and three pairwise independent forms")
    # H includes the undilated gap two. Each argument below is pre-scaling.
    H = features(p, K, u, v, f, 2*np.arange(p) % p)
    base = H.sum(axis=0) - H[0]
    W = one_cell_matrix(K)
    z = np.zeros((len(orbit), len(B)))
    for j, (m, n) in enumerate(B):
        s = T[0]*m % p
        t = (T[1]*m+T[2]*n) % p
        r = (S[1]*m+S[2]*n) % p
        if not s or not t or s == t:
            continue
        for start in range(0, len(orbit), 256):
            sl = slice(start, start+256)
            h = orbit[sl]
            first = H[s*h % p]
            left = first*H[t*h % p]
            right = H[r*h % p] if r and r != s else 0.
            centered = right - (base-first)/p
            coeff = one_cell_sum(left, W)
            z[sl, j] = np.einsum("ij,ij,ij->i", coeff, first, centered)
    return z*(16/K**8)


def decompose(Z):
    """Keep the singular vectors chosen at rho=1 fixed at every dilation."""
    fixed, totals = Z[:, 0], Z.sum(axis=2)
    lines = len(fixed)
    np.testing.assert_allclose(fixed.sum(axis=1), totals[:, 0], atol=1e-14)
    G = fixed.T @ fixed/lines
    eig, V = np.linalg.eigh(G)
    lead = fixed @ V[:, -1]
    if eig[-1] <= 0:
        raise ValueError("the fixed sample is zero")
    lead /= np.linalg.norm(lead)
    coeff = np.fft.fft(totals, axis=1)/totals.shape[1]/np.sqrt(lines)
    spectrum = np.sum(abs(coeff)**2, axis=0)
    mode = lead @ coeff
    peak = np.argmax(abs(mode))
    target = np.mean(totals[:, 0]**2)
    first = eig[-1]*V[:, -1].sum()**2
    np.testing.assert_allclose(abs(mode.sum())**2, first, atol=1e-14)
    np.testing.assert_allclose(spectrum.sum(), np.mean(totals**2), atol=1e-14)
    right = (Z @ V[:, -1])*V[:, -1].sum()
    np.testing.assert_allclose(np.mean(right[:, 0]**2), first, atol=1e-14)
    return (target, spectrum.sum(), spectrum[0], first, np.sum(abs(mode)**2),
            abs(mode[0])**2, abs(mode[peak])**2, np.mean(right**2),
            np.mean(right.mean(axis=1)**2))


def profile(K):
    if K < 4:
        raise ValueError("need a nonempty active sample")
    p, B = next_prime(K**4), sample(K)[0]
    f, orbit = trace(p), powers(p)
    Z = np.stack([radial(p, K, u, v, f, B, orbit) for u, v, _ in directions(p, K)])
    mean_trace = np.einsum("ijk,ijk->", Z, Z)/(len(Z)*len(orbit))
    return [K, p, len(B), len(Z),
            *(f"{x:.12g}" for x in (mean_trace, *decompose(Z)))]


if __name__ == "__main__":
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(["K", "p", "pairs", "denominators", "mean_trace",
                     "fixed_total", "character_diagonal", "trivial_character",
                     "leading_fixed", "left_diagonal", "left_trivial", "left_peak",
                     "right_diagonal", "right_trivial"])
    for K in range(4, 8):
        writer.writerow(profile(K))
