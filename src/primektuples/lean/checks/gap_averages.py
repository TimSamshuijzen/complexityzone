"""All nonzero gap multipliers at a prime near K^4.

Run python -B checks/gap_averages.py from the Lean directory.
"""
from collections import Counter
import csv
from math import gcd
import sys

import numpy as np

from kloosterman_boxes import slopes, trace
from selected_rectangles import next_prime, split


def denominators(p, K, M=1080):
    """Keep ordered coprime denominator pairs, even for coincident lines."""
    J = K*K
    ds = [d for d in range(J+1, 2*J+1) if gcd(d, M*p) == 1]
    for d in ds:
        for e in ds:
            if gcd(d, e) == 1:
                yield d, e


def directions(p, K, M=1080):
    for d, e in denominators(p, K, M):
        js = [j for j in range(1, K*K+1) if gcd(j, d*e*p) == 1]
        yield (*slopes(p, d, e, 1, M=M, h=1), js)


def line_values(p, K, f, u, v, block=1024):
    """Column t-1 uses the scalar t before the j and h averages."""
    interval = np.arange(K, 2*K)
    corner = (u*interval[:, None]+v*interval) % p
    values = np.empty((3, p-1))
    for start in range(1, p, block):
        t = np.arange(start, min(start+block, p))
        matrix = f[(corner*t[:, None, None]) % p]
        _, rep, off = split(matrix)
        values[:, t-1] = off, abs(off), abs(rep-2/K)
    return values


def all_gaps(p, K):
    """Return sample size and three conditional means, indexed by h-1."""
    hs = np.arange(1, p)
    f = trace(p)
    result = np.zeros((3, p-1))
    n = 0
    for u, v, js in directions(p, K):
        row = line_values(p, K, f, u, v)
        for j in js:
            result += row[:, (hs*j) % p - 1]
        n += len(js)
    if not n:
        raise ValueError("empty sample")
    return n, result/n


def row_collisions(p, K):
    """Second moment of the multiplicities of (u*x, v) for h = 1."""
    counts = Counter((u*j*x % p, v*j % p)
                     for u, v, js in directions(p, K)
                     for j in js for x in range(K, 2*K))
    return sum(c*c for c in counts.values()), max(counts.values())


def height_kernel(p, J):
    """Intersection of the j interval and its dilate, with minimal height."""
    counts = Counter()
    height = {}
    for j in range(1, J+1):
        inv = pow(j, -1, p)
        for k in range(1, J+1):
            t = k*inv % p
            counts[t] += 1
            height[t] = min(height.get(t, J+1), max(j, k)//gcd(j, k))
    return counts, height


def radial_terms(p, K, h, M=1080):
    """Signed Fourier contributions indexed by the divisor a and frequency n.

    Return terms including the sample normalization and the Möbius sign.
    The scalar zero is assigned value zero before applying the FFT.
    """
    J = K*K
    if not J < p or h % p == 0:
        raise ValueError("require J < p and a nonzero gap modulo p")
    mu = [0, 1]+[0]*(J-1)
    for a in range(1, J+1):
        for b in range(2*a, J+1, a):
            mu[b] -= mu[a]
    active = [a for a in range(1, J+1) if mu[a]]
    lines = {}
    count = 0
    f = trace(p)
    for d, e in denominators(p, K, M):
        u, v = slopes(p, d, e, 1, M=M, h=1)
        off = line_values(p, K, f, u, v)[0]
        for a in active:
            if d*e % a == 0:
                if a not in lines:
                    lines[a] = np.zeros(p)
                lines[a][1:] += off
                count += mu[a]*(J//a)
    terms = {}
    for a, row in lines.items():
        window = np.zeros(p)
        window[1:J//a+1] = 1
        freq = (np.arange(p)*pow(h*a, -1, p)) % p
        terms[a] = mu[a]*np.fft.fft(row)[freq]*np.fft.ifft(window)/count
    return terms


def profile(K):
    p = next_prime(K**4)
    n, (signed, off, rep) = all_gaps(p, K)
    err = off+rep
    collisions, peak = row_collisions(p, K)
    numbers = (signed[1], off[1], off[p-3], np.max(abs(signed)), off.mean(),
               off.max(), rep.max(), np.sum((K*err)**4), collisions/(n*K))
    return [K, p, n, *(f"{value:.12f}" for value in numbers), peak]


if __name__ == "__main__":
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(["K", "p", "triples", "signed_plus2", "abs_plus2",
                     "abs_minus2", "max_abs_signed", "mean_abs", "max_abs",
                     "max_rep_error", "sum_scaled_fourth", "row_collision_ratio",
                     "max_row_multiplicity"])
    for K in range(3, 9):
        writer.writerow(profile(K))
