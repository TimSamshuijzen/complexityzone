"""Signed even character ratios in the prescribed gap-two sample."""
import csv
import sys

import numpy as np

from constant_direction import radial
from fixed_triangles import sample
from gap_averages import directions
from kloosterman_boxes import trace
from scalar_ratios import powers
from selected_rectangles import next_prime


def modal_energy(Z):
    """Columns are fixed right modes. Include the squared overlap with ones."""
    fixed = Z[:, 0]
    eig, V = np.linalg.eigh(fixed.T @ fixed / len(Z))
    if eig[0] <= 0:
        raise ValueError("the archived samples require positive definite Gram matrices")
    weights = V.sum(axis=0)**2
    energy = np.zeros(Z.shape[1:])
    for row in Z:
        energy += (row @ V)**2
    energy *= weights / len(Z)
    np.testing.assert_allclose(energy[0], eig*weights, atol=1e-14)
    np.testing.assert_allclose(energy[0].sum(), np.mean(fixed.sum(axis=1)**2), atol=1e-14)
    n = len(energy)//2
    np.testing.assert_allclose(energy[:n], energy[n:], atol=1e-14)
    return (energy[:n]+energy[n:])/2


def generator_stats(f):
    """For every generator, bound all intervals and measure half-length windows."""
    n = len(f)
    if n < 2 or np.any(f < 0):
        raise ValueError("need a nonnegative function on a nontrivial group")
    j = np.arange(n)
    units = j[np.gcd(j, n) == 1]
    result = []
    kernel = 1/(2*np.minimum(j[1:], n-j[1:]))
    for start in range(0, len(units), 64):
        rows = f[units[start:start+64, None]*j % n]
        ratios = np.fft.fft(rows, axis=1)/n
        err = ratios-f[0]/n
        # The centered sequence sums to zero, so wrapped intervals work too.
        prefix = np.cumsum(err, axis=1)
        half = np.max(abs(np.roll(prefix, -int(n//2), axis=1)-prefix), axis=1)
        cost = rows[:, 1:] @ kernel
        # Enumerate the most imbalanced prefix, a second diagnostic.
        peak = np.max(abs(prefix), axis=1)
        if np.any(np.maximum(peak, half) > cost + 1e-12*max(1., f.max())):
            raise AssertionError("interval estimate failed")
        result.append(np.column_stack((cost, peak, half)))
    return np.concatenate(result)


def triangular_bounds(F, length):
    """Upper bounds for every generator and mode, from the ratio coefficients."""
    n = len(F)
    if not 1 <= length <= n or np.any(F < 0):
        raise ValueError("use a nonnegative function and a length between 1 and n")
    j = np.arange(n)
    units = j[np.gcd(j, n) == 1]
    H = np.fft.fft(F, axis=0).real/n
    offsets = np.arange(1, length)
    weights = 2*(length-offsets)
    result = []
    for start in range(0, len(units), 64):
        block = units[start:start+64, None]*offsets % n
        value = length*H[0]+np.einsum("l,ali->ai", weights, H[block])
        result.append(value*(n/length**2))
    bounds = np.concatenate(result)
    if np.any(bounds < F[0]-1e-12*max(1., F.max())):
        raise AssertionError("triangular upper bound failed")
    return bounds


def profile(K):
    if K < 4:
        raise ValueError("need a nonempty active sample")
    p, B = next_prime(K**4), sample(K)[0]
    f, orbit = trace(p), powers(p)
    Z = np.stack([radial(p, K, u, v, f, B, orbit) for u, v, _ in directions(p, K)])
    modes = modal_energy(Z)
    total = modes.sum(axis=1)
    ratios = np.fft.fft(total)/len(total)
    np.testing.assert_allclose(ratios.sum(), total[0], atol=1e-14)
    costs, peaks, halves = generator_stats(total).T
    length = (len(total)+K-1)//K
    upper = triangular_bounds(modes, length)
    values = (total[0], total.mean(), ratios[1:].real.sum(), abs(ratios[1:]).sum(),
              modes[0, -1], modes[:, -1].mean(), costs.mean(), peaks.max(),
              halves[0], halves.mean(), halves.max(), length, upper.sum(axis=1).mean(),
              upper.sum(axis=1).min(), upper.min(axis=0).sum())
    return [K, p, len(B), len(Z), len(total), len(costs), *(f"{x:.12g}" for x in values)]


if __name__ == "__main__":
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(["K", "p", "pairs", "denominators", "even", "generators",
                     "fixed_total", "right_diagonal", "signed_nontrivial",
                     "absolute_nontrivial", "leading_fixed", "leading_diagonal",
                     "mean_bound", "worst_prefix", "first_half_error",
                     "mean_half_error", "worst_half_error", "length", "mean_upper",
                     "best_upper", "modal_upper"])
    for K in range(4, 8):
        writer.writerow(profile(K))
