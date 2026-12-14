"""Gap two with the semiprime strip removed. Run from the Lean directory."""
import csv
from math import isqrt, log, prod
import sys

import numpy as np
from numba import njit

from even_pairs import factor_segment
from survival import primes_through


@njit
def ramp_values(first, sizes, factors, widths):
    """The unsuppressed A, before deleting pairs containing two-factor entries."""
    out = np.zeros((len(sizes), len(widths)))
    work = np.empty(1 << 10, dtype=np.int64)
    work[0] = 1
    widest = np.max(widths)
    for i, k in enumerate(sizes):
        if k == 0:
            continue
        if k == 1:
            out[i, :] = 1
            continue
        n = first + 2*i
        length = 1
        for j in range(k):
            for r in range(length):
                work[length+r] = -factors[i, j]*work[r]
            length *= 2
        total = log(n)
        flat = (0.5-widest)*total
        base = 0.
        for r in range(length):
            d = abs(work[r])
            if d > n//d:
                continue
            sign = 1 if work[r] > 0 else -1
            ld = log(d)
            if ld <= flat:
                base += sign
            else:
                for j, width in enumerate(widths):
                    out[i, j] += sign*min(1., (0.5-ld/total)/width)
        out[i, :] += base
    return out


@njit
def add(size, vals, mass, absolute):
    for i in range(len(size)-1):
        a, b = size[i], size[i+1]
        for j in range(vals.shape[1]):
            term = vals[i, j]*vals[i+1, j]
            mass[j, a, b] += term
            absolute[j, a, b] += abs(term)


def experiment(x, widths, segment=131072):
    widths = np.array(widths, dtype=np.float64)
    if not (3 <= x <= 10**10 and len(widths) and np.all((0 < widths) & (widths < .5))):
        raise ValueError("use endpoints from 3 to 10^10 and widths in (0,1/2)")
    primes = np.array(primes_through(isqrt(x+2)), dtype=np.int64)
    mass, absolute = np.zeros((2, len(widths), 11, 11))
    for first in range(3, x+1, 2*segment):
        count = min(segment, (x-first)//2+1)
        size, factors = factor_segment(first, count+1, primes)
        add(size, ramp_values(first, size, factors, widths), mass, absolute)
    return mass, absolute


def summarize(m, a):
    pp = m[1, 1]
    pt = m[1].sum() - m[1, 2]
    tp = m[:, 1].sum() - m[2, 1]
    tt = m.sum() - m[2].sum() - m[:, 2].sum() + m[2, 2]
    strip = a[2].sum() + a[:, 2].sum() - a[2, 2]
    return (pp, pt, tp, tt, m[3:, 3:].sum(), m[3, 3], a[3:, 3:].sum(), strip)


def output(writer, endpoints=(10**5, 10**6, 10**7, 10**8), widths=(.01, .001)):
    singular = 2*prod(1-1/(p-1)**2 for p in primes_through(10**6)[1:])
    writer.writerow("x,width,PP,PT,TP,TT,BB,B33,abs_BB,abs_strip".split(","))
    for x in endpoints:
        scale = singular*x/log(x)**2
        mass, absolute = experiment(x, widths)
        for width, m, a in zip(widths, mass, absolute):
            writer.writerow([x, width, *(f"{v/scale:.10g}" for v in summarize(m, a))])


if __name__ == "__main__":
    output(csv.writer(sys.stdout, lineterminator="\n"))
