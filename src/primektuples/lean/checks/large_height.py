"""Signed large-height lags and large first-scalar fibres at gap two."""
import csv
from math import isqrt
from pathlib import Path
import sys

import numpy as np
from numba import njit

from direction_lags import orbit_heights
from direction_moment import active_forms, moment
from partial_triples import masks
from scalar_ratios import powers


def band_moments(K, p):
    """Fourth powers of the multiplicative Fourier coefficients of F(x)F(rx)."""
    g = powers(p)
    numerator, _ = masks(K, p, g)
    f = np.tile(numerator/3., 2)
    n = len(f)
    fourth = np.zeros(n)
    for start in range(0, n, 64):
        rows = np.arange(start, min(start+64, n))
        shifted = f[(np.arange(n)+rows[:, None]) % n]*f
        coeff = np.fft.fft(shifted, axis=1)/n
        fourth[rows] = (abs(coeff)**4).sum(axis=1)
    return fourth


@njit
def heavy_lags(amps, loc, mass, mask, labels, members, threshold, n):
    """Enumerate ordered sample pairs by a necessary norm test at each fibre.

    Each row of members lists the vector/cell indices in one scalar/cell fibre.
    The ratio of the two first inputs at the two samples cancels the scalar.
    """
    size = len(members)
    out = np.zeros(n)
    visits = np.zeros(size)
    norms = np.zeros(len(amps))
    for i in range(size):
        for s in range(len(amps)):
            sq = 0.
            for j in members[i]:
                if j >= 0:
                    sq += amps[s, j]**2
            norms[s] = np.sqrt(sq)
        order = np.argsort(norms)[::-1]
        for s in order:
            if norms[s]*norms[order[0]] < threshold*(1-1e-12):
                break
            for t in order:
                if norms[s]*norms[t] < threshold*(1-1e-12):
                    break
                a = 0.
                for j in members[i]:
                    if j >= 0:
                        a += amps[s, j]*amps[t, j]
                if abs(a) <= threshold:
                    continue
                visits[i] += mass[s]*mass[t]
                u, v = loc[s], loc[t]
                base = labels[v, i]-labels[u, i]
                for h in range(size):
                    f = mask[u, i, h]*mask[v, i, h]
                    if not f:
                        continue
                    b = 0.
                    for j in members[h]:
                        if j >= 0:
                            b += amps[s, j]*amps[t, j]
                    # If both fibres are large each order occurs naturally.
                    # Otherwise explicitly include the reversed anchor pair.
                    lag = (labels[v, h]-labels[u, h]-base) % n
                    value = mass[s]*mass[t]*a*b*f
                    out[lag] += value
                    if abs(b) <= threshold:
                        out[(-lag) % n] += value
    return out, visits


def sample_data(K, p, first_only):
    forms = active_forms(K, p)
    if first_only:
        forms = forms[:1]
    scalars, inv = np.unique(forms[:, 0], return_inverse=True)
    inv = inv.ravel()
    coord = np.arange(K, 2*K)
    x = np.tile(np.repeat(coord, K), len(scalars))
    y = np.tile(coord, len(scalars)*K)
    cells = K*K
    members = np.full((len(x), np.bincount(inv).max()), -1, dtype=int)
    for l in range(len(scalars)):
        indices = np.flatnonzero(inv == l)
        for z in range(cells):
            members[l*cells+z, :len(indices)] = indices*cells+z
    select = np.ix_(members[:, 0], members[:, 0])
    logs = np.full(p, -1, dtype=int)
    logs[powers(p)] = np.arange(p-1)
    all_amps, locations, masses, tests, labels = [], [], [], [], []

    def store(t, products, test, scale, mass, amps):
        locations.extend([len(tests)]*len(scale))
        all_amps.append(amps)
        masses.append(mass)
        tests.append(test[select])
        labels.append(logs[(y-t*x) % p])

    previous = moment(K, p, store, first_only=first_only)
    return (np.vstack(all_amps), np.array(locations), np.concatenate(masses),
            np.stack(tests), np.stack(labels), members), previous


def split(K, p, first_only, delta=1/36):
    data, previous = sample_data(K, p, first_only)
    large, prob = heavy_lags(*data, K**(delta-2), p-1)
    large /= K**4
    old = np.loadtxt(Path(__file__).with_name("direction_lags.csv"),
                     delimiter=",", skiprows=1)
    rows = old[old[:, 0] == K]
    if int(rows[0, 2]) != data[0].shape[1]//(K*K):
        raise ArithmeticError("different primitive vector sample")
    np.testing.assert_array_equal(rows[:, 4], powers(p))
    np.testing.assert_array_equal(rows[:, 5], orbit_heights(p, powers(p)))
    np.testing.assert_allclose(rows[:, 6].sum(), previous[3], rtol=1e-10)
    np.testing.assert_allclose(large, np.roll(large[::-1], 1), atol=previous[3]*1e-10)
    if np.any(abs(large) > rows[:, 7]+previous[3]*1e-11):
        raise ArithmeticError("large fibres exceed all absolute products")
    return rows, large, prob


HEADER = ("K,p,vectors,height,count,absolute,sum_abs_signed,signed,ordinary,"
          "large_fibres,ordinary_abs_sum,large_abs_sum,mean_fourth")


def output(writer, cutoff=8):
    writer.writerow(HEADER.split(","))
    for K, p in ((5, 631), (6, 1297), (8, 4099)):
        if K > cutoff:
            continue
        rows, large, prob = split(K, p, K == 8)
        f4 = band_moments(K, p)
        print(f"K={K} max_pair_probability={prob.max():.12g} "
              f"mean_pair_probability={prob.mean():.12g} fourth={f4.mean():.12g} "
              f"cutoff={isqrt(p)//2}", file=sys.stderr)
        for h in sorted(set(rows[:, 5].astype(int))):
            use = rows[:, 5] == h
            signed, total = rows[use, 6:].T
            large_h = large[use]
            ordinary = signed-large_h
            numbers = (total.sum(), abs(signed).sum(), signed.sum(), ordinary.sum(),
                       large_h.sum(), abs(ordinary).sum(), abs(large_h).sum(), f4[use].mean())
            writer.writerow([K, p, int(rows[0, 2]), h, int(use.sum()),
                             *(f"{a:.14g}" for a in numbers)])


if __name__ == "__main__":
    output(csv.writer(sys.stdout, lineterminator="\n"), int(sys.argv[1]) if len(sys.argv) > 1 else 8)
