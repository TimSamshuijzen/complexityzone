"""Translation, modulation and block projection checks for the fixed-gap sum.

Run python -B checks/level_translates.py from the Lean directory.
"""
import csv
from itertools import combinations, product
from math import gcd, sqrt
import sys

import numpy as np

from gap_averages import denominators
from kloosterman_boxes import trace
from quartic_fibres import coefficients
from selected_rectangles import next_prime


def weight(p, K, m, h=2):
    if K*K >= p or h % p == 0:
        raise ValueError("need K^2 < p and h nonzero")
    j = np.array([s for s in range(1, K*K+1) if gcd(s, m) == 1])
    return trace(p)[(h*np.outer(j, np.arange(p))) % p].sum(axis=0)/K


def ambiguity(w):
    """Rows are shifts. Columns are linear phase frequencies."""
    p = len(w)
    return np.array([np.fft.fft(np.roll(w, -b)*w.conj())/p for b in range(p)])


def carrier(p, a, b):
    r = np.arange(p)
    return np.exp(2j*np.pi*((a*r*r+b*r) % p)/p)


def project(v, lengths, step=1, offset=0, a=0, b=0):
    """Orthogonal projection onto a quadratic phase times block constants."""
    p = len(v)
    if sum(lengths) != p or min(lengths) < 1 or gcd(step, p) != 1:
        raise ValueError("need a cyclic ordering and a partition")
    order = (offset+step*np.arange(p)) % p
    phase = carrier(p, a, b)
    result = v*phase.conj()
    start = 0
    for length in lengths:
        part = order[start:start+length]
        result[part] = result[part].mean()
        start += length
    return result*phase


def field_tables(p):
    """A square root of each input in F_p[sqrt(v)] for one nonsquare v."""
    inv = np.array([0]+[pow(i, -1, p) for i in range(1, p)])
    v = next(i for i in range(2, p) if pow(i, (p-1)//2, p) == p-1)
    roots = np.zeros((p, 2), dtype=np.int64)
    for i in range(1, p):
        roots[i*i % p, 0] = i
        roots[i*i*v % p, 1] = i
    return inv, v, roots


def fibres(p, corners, f, tables):
    """Recover P(r) by two 1D Fourier transforms and detect critical levels."""
    inv, v, roots = tables
    H = f[(corners[:, :, None]*np.arange(p)) % p].prod(axis=1)
    spec = np.fft.fft(H, axis=1)[:, inv]
    spec[:, 0] = ((p-1)**3-(p*p-3*p+3))/p
    raw = np.fft.fft(spec, axis=1)
    P = np.rint(raw.real).astype(np.int64)
    if np.max(abs(raw-P)) > 1e-4:
        raise ArithmeticError("level counts failed to round")
    signs = np.array([(1,)+s for s in product((1, -1), repeat=3)])
    real, imag = (signs @ roots[corners] % p).transpose(2, 0, 1)
    levels = (real*real+v*imag*imag) % p
    rows, cols = np.nonzero((real*imag) % p == 0)
    extra = np.zeros_like(P)
    np.add.at(extra, (rows, levels[rows, cols]), 1)
    return H, P, extra


def line_data(p, K, d, e, f, tables, h=2):
    """Compute Y with the singular levels of each individual rectangle removed."""
    pairs = list(combinations(range(K, 2*K), 2))
    corners = np.array([coefficients(p, d, e, x, y) for x in pairs for y in pairs])
    H, P, extra = fibres(p, corners, f, tables)
    residual = P-(p*p-4*p+11)
    residual[:, 0] = 0
    residual[extra != 0] = 0
    # Each choice of two unordered pairs gives four ordered rectangles.
    y = residual.sum(axis=0)*4/(K**4*sqrt(p))
    js = np.array([j for j in range(1, K*K+1) if gcd(j, d*e) == 1])
    direct = H[:, h*js % p].sum()*4/K**4
    return y, direct, len(js)


def profile(K, h=2):
    p = next_prime(K**4)
    f, tables = trace(p), field_tables(p)
    J = K*K
    lengths = [J]*(p//J)
    lengths[-1] += p % J
    n = 0
    direct = full = smooth = rough = 0.
    for d, e in denominators(p, K):
        y, signed, count = line_data(p, K, d, e, f, tables, h)
        w = weight(p, K, d*e, h)
        py, pw = project(y, lengths), project(w, lengths)
        n += count
        direct += signed
        full += K*np.vdot(y, w).real/p
        smooth += K*np.vdot(py, pw).real/p
        rough += K*np.vdot(y-py, w-pw).real/p
    if not np.isclose(full, smooth+rough, rtol=0, atol=1e-10):
        raise ArithmeticError("projection split failed")
    return [K, p, n, *(f"{x/n:.12f}" for x in (direct, full, smooth, rough))]


if __name__ == "__main__":
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(["K", "p", "triples", "signed", "regular", "block_means", "within_blocks"])
    for K in range(3, 7):
        writer.writerow(profile(K))
