"""Selected inverse frequencies. Run python -B checks/selected_frequencies.py.

The sample uses all integer m in the dyadic interval, one fixed y, and
the reciprocal form of the phase including the Poisson correction.
"""
from collections import defaultdict
import csv
from math import gcd, lcm
import sys

import numpy as np


def data(K, a, M=1080):
    """Both transitions have B=K^4 and H=K^(2a+2)."""
    A, B, H = K**a, K**4, K**(2*a+2)
    y = next(t for t in range(B+1, 2*B+1) if gcd(t, M) == 1)
    ds = [d for d in range(A+1, 2*A+1) if gcd(d, M) == 1]
    return A, H, y, ds


def period(r, M, u, h, K):
    """A full period of m for one r=dy. Non-units have entry zero."""
    inv = np.fromiter((pow(m*M, -1, r) if gcd(m, r) == 1 else -1
                       for m in range(r)), dtype=np.int64, count=r)
    t = u*pow(r, -1, M)/M - h*inv/r
    z = np.exp(2j*np.pi*t)
    z[inv < 0] = 0
    values = np.zeros(r, dtype=complex)
    for _ in range(K):
        values = values*z+z
    return values*z**(K-1)


def selected(H, y, ds, K, M=1080, u=1, h=2):
    """Sum over d,k at each of the selected inverses of y."""
    values = np.zeros(H, dtype=complex)
    for d in ds:
        r = y*d
        start = (H+1) % r
        row = np.roll(period(r, M, u, h, K), -start)
        blocks, rem = divmod(H, r)
        if blocks:
            values[:blocks*r].reshape(blocks, r)[:] += row
        values[blocks*r:] += row[:rem]
    return values


def unit_count(H, n):
    """Count m in (H,2H] with gcd(m,n)=1 by inclusion and exclusion."""
    pieces = {1: 1}
    p = 2
    while p*p <= n:
        if n % p == 0:
            pieces.update({p*d: -s for d, s in pieces.items()})
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        pieces.update({n*d: -s for d, s in pieces.items()})
    return sum(s*((2*H)//d-H//d) for d, s in pieces.items())


def diagonal(H, y, ds, K):
    """Count surviving ordered pairs of exactly equal fractions."""
    groups = defaultdict(list)
    for d in ds:
        for k in range(K, 2*K):
            g = gcd(k, d)
            groups[k//g, d//g].append(d)
    terms = defaultdict(int)
    for group in groups.values():
        for d in group:
            for e in group:
                terms[lcm(y, d, e)] += 1
    return sum(v*unit_count(H, n) for n, v in terms.items())


def profile(K, a, M=1080, u=1):
    A, H, y, ds = data(K, a, M=M)
    main = diagonal(H, y, ds, K)
    for h in (2, -2):
        values = selected(H, y, ds, K, M, u, h)
        total = np.sum(abs(values)**2)
        yield [a, K, H, A, y, len(ds), h, u, main, f"{total/H:.9f}",
               f"{total/(H*A*A):.12f}", f"{total/main:.10f}"]


if __name__ == "__main__":
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(["a", "K", "H", "A", "y", "d_count", "h", "u",
                     "diagonal", "second_mean", "mean_over_A2", "total_over_diagonal"])
    for a, end in [(3, 5), (2, 8)]:
        for K in range(2, end+1):
            writer.writerows(profile(K, a))
