"""All relative directions in the off-diagonal second moment at gap two."""
import csv
from math import gcd, isqrt
from pathlib import Path
import sys

import numpy as np

from direction_moment import active_forms, moment
from mobius_squares import archived
from scalar_ratios import powers


def autocorrelation(values):
    """Sum the circular autocorrelations of the rows, with counting measure."""
    n = values.shape[1]
    power = np.zeros(n//2+1)
    for start in range(0, len(values), 256):
        a = np.fft.rfft(values[start:start+256], axis=1)
        power += np.sum(abs(a)**2, axis=0)
    return np.fft.irfft(power, n=n)


def orbit_heights(p, g):
    """Minimum rational height in the coset of the six signed cube roots."""
    size = (p-1)//6
    logs = np.full(p, -1, dtype=int)
    logs[g] = np.arange(p-1) % size
    h = np.full(size, p, dtype=int)
    for v in range(1, isqrt(p)+2):
        inv = pow(v, -1, p)
        for u in range(1, isqrt(p)+2):
            if gcd(u, v) == 1:
                r = logs[u*inv % p]
                h[r] = min(h[r], max(u, v))
    if p in h:
        raise ArithmeticError("missing rational representative")
    return np.tile(h, 6)


def spectrum(K, p, *, first_only=False):
    """Retain one direction vector per unordered nonparallel block."""
    n = p-1
    g = powers(p)
    log = np.full(p, -1, dtype=int)
    log[g] = np.arange(n)
    v = 1 if first_only else len(active_forms(K, p))
    x = np.tile(np.repeat(np.arange(K, 2*K), K), v)
    y = np.tile(np.arange(K, 2*K), v*K)
    i, j = np.nonzero(np.triu(x[:, None]*y != y[:, None]*x, 1))
    row = np.arange(len(i))
    signed = np.zeros((len(i), n))
    absolute = np.zeros_like(signed)
    by_scale = {}

    def record(t, products, mask, scale, mass, amps):
        # The scalar ratio c cancels in g'/g. No folding by sign here.
        labels = log[(y-t*x) % p]
        if np.min(labels) < 0:
            raise ArithmeticError("inadmissible direction")
        column = (labels[j]-labels[i]) % n
        signed[row, column] = products[i, j]
        envelope = (abs(amps).T @ (mass[:, None]*abs(amps)))*abs(mask)
        absolute[row, column] = envelope[i, j]
        for a, w, u in zip(scale, mass, amps):
            if a not in by_scale:
                by_scale[a] = np.zeros_like(products)
            by_scale[a] += w*np.outer(u, u)*mask

    old = moment(K, p, record, first_only=first_only)
    if not first_only:
        table = np.loadtxt(Path(__file__).with_name("direction_moment.csv"),
                           delimiter=",", skiprows=1)
        np.testing.assert_allclose(old, table[table[:, 0] == K][0], atol=1e-21, rtol=1e-9)
    # Reversing the ordered block inverts the ratio and the lag. Each real
    # row already has symmetric autocorrelation, so restore both orders here.
    corr = autocorrelation(signed)*2/K**4
    bound = autocorrelation(absolute)*2/K**4
    same_scale = sum(np.sum(a**2) for a in by_scale.values())/K**4
    np.testing.assert_allclose(corr.sum(), old[3], rtol=1e-10)
    np.testing.assert_allclose(corr[0], old[4]+old[5], rtol=1e-10)
    np.testing.assert_allclose(corr[1:].sum(), old[6], atol=old[3]*1e-11)
    np.testing.assert_allclose(corr[1:], corr[:0:-1], atol=old[3]*1e-13)
    if np.any(abs(corr) > bound+bound[0]*1e-13):
        raise ArithmeticError("absolute envelope exceeded")
    return g, corr, bound, old, same_scale


def output(writer, cutoff=8):
    writer.writerow("K,p,vectors,exponent,ratio,orbit_height,signed,absolute".split(","))
    for K, C in archived():
        p = len(C)
        if K > cutoff or p % 6 != 1:
            continue
        first = K > 6
        g, corr, bound, old, same_scale = spectrum(K, p, first_only=first)
        count = 1 if first else len(active_forms(K, p))
        print(f"K={K} vectors={count} total={old[3]:.14g} diagonal={old[4]:.14g} "
              f"equal_scale={same_scale:.14g}", file=sys.stderr)
        for j, (a, h) in enumerate(zip(g, orbit_heights(p, g))):
            writer.writerow([K, p, count, j, a, h, f"{corr[j]:.14g}", f"{bound[j]:.14g}"])


if __name__ == "__main__":
    output(csv.writer(sys.stdout, lineterminator="\n"), int(sys.argv[1]) if len(sys.argv) > 1 else 8)
