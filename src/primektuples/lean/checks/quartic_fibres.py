"""Quartic level counts for a rectangle over an odd prime field.

Run python -B checks/quartic_fibres.py from the Lean directory.
"""
import csv
from math import comb, sqrt
import sys

import numpy as np

from kloosterman_boxes import slopes, trace


def coefficients(p, d, e, rows, cols):
    """The two diagonals, in order, at gap and scalar both one."""
    u, v = slopes(p, d, e, 1, h=1)
    x, X = rows
    y, Y = cols
    return tuple((u*i+v*j) % p for i, j in ((x, y), (X, Y), (x, Y), (X, y)))


def histogram(p, a, b):
    """Count (X+Y, a/X+b/Y) for X,Y nonzero via the quadratic formula."""
    uv = np.outer(np.arange(p), np.arange(p)) % p
    leg = -np.ones(p, dtype=np.int64)
    leg[0] = 0
    leg[np.arange(1, p)**2 % p] = 1
    counts = 1+leg[((uv-a-b)**2-4*a*b) % p]
    counts[0, :] -= 1
    counts[:, 0] -= 1
    return counts


def counts(p, c):
    """Add the two diagonal pairs by circular convolution, keeping both axes."""
    a, b, d, e = c
    if 0 in c or len(set(c)) != 4 or (a+b-d-e) % p:
        raise ValueError("four different nonzero corners with equal diagonal sums required")
    ft = np.fft.fft2
    raw = np.fft.ifft2(ft(histogram(p, a, b))*ft(histogram(p, d, e)))
    table = np.rint(raw.real).astype(np.int64)
    if np.max(abs(raw-table)) > 1e-4 or table.sum() != (p-1)**4:
        raise ArithmeticError("check the rounding of the integer counts")
    C, rem = divmod(int(table[0, 0]), p-1)
    if rem:
        raise ArithmeticError("incomplete projective orbits")
    return C, table[1]


def critical(p, c):
    """Count geometric extra nodes above rational levels, including nonsplit roots.

    P(T) starts at T. Each new c replaces it by P(T+sqrt(c)) P(T-sqrt(c)).
    The result is a degree-eight polynomial in T^2.
    """
    poly = [0, 1]
    for a in c:
        even, odd = [0]*len(poly), [0]*len(poly)
        for k, lead in enumerate(poly):
            for i in range(k+1):
                dest = odd if i % 2 else even
                dest[k-i] += lead*comb(k, i)*pow(a, i//2, p)
        poly = [0]*(2*len(even)-1)
        for i in range(len(even)):
            for j in range(len(even)):
                poly[i+j] += even[i]*even[j]-a*odd[i]*odd[j]
        poly = [z % p for z in poly]
    if any(poly[1::2]) or poly[0] == 0:
        raise ArithmeticError("expected an even polynomial prime to T")
    out = np.zeros(p, dtype=int)
    for r in range(1, p):
        f = poly[::2][::-1]
        while len(f) > 1:
            for i in range(1, len(f)):
                f[i] = (f[i]+f[i-1]*r) % p
            if f.pop():
                break
            out[r] += 1
    return out


def reconstruct(p, c):
    C, P = counts(p, c)
    ell = p-5-C
    extra = critical(p, c)
    residual = P[1:]-(p*p-4*p+11)
    if ell*ell > 4*p or np.any(abs(residual) > (6-extra[1:])*p):
        raise ArithmeticError("trace bound exceeded")
    f = trace(p)
    t = np.arange(1, p)
    kernel = f[np.outer(t, t) % p]
    direct = f[np.outer(t, c) % p].prod(axis=1)
    correction = -(2*p+(p+1)*ell)/p**2
    rebuilt = kernel @ residual / p**1.5 + correction
    if not np.allclose(direct, rebuilt, atol=1e-10, rtol=0):
        raise ArithmeticError("product reconstruction failed")
    smooth = kernel @ np.where(extra[1:] == 0, residual, 0) / p**1.5
    return C, P, extra, direct, smooth


def profile(p, c):
    C, P, extra, direct, smooth = reconstruct(p, c)
    tr = P[1:]-(p*p-4*p+11)
    return [p, *c, C, p-5-C, int(P[0]), np.count_nonzero(extra), int(extra.sum()),
            f"{max(abs(tr))/p:.10f}", f"{direct[1]:.10f}", f"{smooth[1]:.10f}",
            f"{max(abs(direct-smooth))*sqrt(p):.10f}"]


EXAMPLES = [(p, (1, 4, 2, 3)) for p in (7, 11, 13, 17, 29, 53, 73)]
EXAMPLES += [(83, coefficients(83, 11, 13, (3, 5), (3, 4))),
             (101, (1, 64, 16, 49)),
             (257, coefficients(257, 17, 19, (4, 7), (5, 6))),
             (631, coefficients(631, 29, 31, (5, 8), (6, 9)))]


if __name__ == "__main__":
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(["p", "a", "b", "c", "d", "C", "elliptic_trace", "P0",
                     "critical_levels", "geometric_nodes_over_rational_levels",
                     "max_abs_tau", "product_at_2", "smooth_at_2", "max_scaled_error"])
    for args in EXAMPLES:
        writer.writerow(profile(*args))
