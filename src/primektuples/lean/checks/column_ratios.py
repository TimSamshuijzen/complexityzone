"""Count critical and fully lifted choices for four independent rectangles.

Run python -B checks/column_ratios.py from the Lean directory.
"""
from collections import Counter
import csv
from itertools import product
from math import gcd, isqrt
import sys

import numpy as np

from kloosterman_boxes import units
from prime_squares import corners


def ratios(interval, modulus):
    """Ordered pairs with unit coordinates and a given unit ratio."""
    xs = [x for x in interval if gcd(x, modulus) == 1]
    return Counter(y*pow(x, -1, modulus) % modulus for x in xs for y in xs)


def rectangle_counts(p, interval, c, t, roots):
    """Multiplicity of (sum of signed roots, sum of derivatives) mod (p²,p)."""
    q = p*p
    options = {}
    for x, y in product(interval, repeat=2):
        r = roots.get(c*(x+t*y) % q)
        if r is not None:
            d = c*y*pow(2*r, -1, p) % p
            options[x, y] = ((r, d), (-r, -d))
    counts = np.zeros((q, p), dtype=np.int64)
    for rect in product(interval, repeat=4):
        choices = [options.get(key, ()) for key in corners([rect])]
        for (r, a), (s, b), (u, d), (v, e) in product(*choices):
            counts[(r+s+u+v) % q, (a+b+d+e) % p] += 1
    return counts


def fourth_count(counts):
    """Convolve two copies, round to integer counts and pair with their negatives."""
    pairs = np.fft.ifft2(np.fft.fft2(counts)**2)
    rounded = np.rint(pairs.real).astype(np.int64)
    if np.max(abs(pairs-rounded)) > 1e-3 or rounded.min() < 0:
        raise ArithmeticError("Inaccurate convolution")
    opposite = np.roll(rounded[::-1, ::-1], (1, 1), axis=(0, 1))
    if not np.array_equal(rounded, opposite) or rounded.sum() != int(counts.sum())**2:
        raise ArithmeticError("Invalid pair counts")
    return sum(int(a)**2 for a in rounded[rounded != 0])


def totals(p, interval):
    """Unnormalized E and L for all sixteen coordinates drawn from interval."""
    q = p*p
    roots = {r*r % q: r for r in units(q)}
    other = next(a for a in range(2, p) if a not in roots)
    critical = lifted = 0
    for c in (1, other):
        for t in range(1, p):
            arr = rectangle_counts(p, interval, c, t, roots)
            critical += fourth_count(arr.reshape(p, p, p).sum(axis=0))
            lifted += fourth_count(arr)
    return critical, lifted


def profile(p):
    P = isqrt(p)+1
    interval = range(P, 2*P)
    counts = ratios(interval, p)
    E, L = totals(p, interval)
    scale = P**16
    return [p, P, len(counts), max(counts.values()), E, L,
            f"{p*E/scale:.10f}", f"{p*L/scale:.10f}", f"{(p*L-E)/(2*scale):.10f}"]


if __name__ == "__main__":
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(["p", "P", "ratios", "largest", "critical", "lifted",
                     "p_mean_E", "p_mean_L", "fourth_over_p2"])
    for prime in (7, 11, 13, 17, 19, 23, 29, 31, 37, 43, 53):
        writer.writerow(profile(prime))
