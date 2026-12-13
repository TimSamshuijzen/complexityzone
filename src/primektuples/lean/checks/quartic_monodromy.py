"""Short block covariances and determinant tests for quartic level traces.

Run python -B checks/quartic_monodromy.py from the Lean directory.
"""
from collections import Counter
import csv
from itertools import product
from math import sqrt
import sys

import numpy as np

from kloosterman_boxes import trace
from level_translates import fibres, field_tables


def signed_levels(p, corners, tables):
    """Eight geometric levels as pairs in the quadratic extension."""
    _, v, roots = tables
    levels = Counter()
    for tail in product((-1, 1), repeat=3):
        a, b = map(int, np.array((1,)+tail) @ roots[list(corners)] % p)
        levels[((a*a+v*b*b) % p, 2*a*b % p)] += 1
    return levels


def determinants(p, corners):
    """Quadratic character of the monic critical polynomial at rational r."""
    tables = field_tables(p)
    _, v, _ = tables
    levels = signed_levels(p, corners, tables)
    result = []
    for r in range(p):
        a, b = 1, 0
        for x, y in levels.elements():
            a, b = (a*(r-x)-v*b*y) % p, (b*(r-x)-a*y) % p
        if b:
            raise ArithmeticError("critical polynomial did not descend")
        sign = pow(a, (p-1)//2, p)
        result.append(-1 if sign == p-1 else sign)
    return result


def extension_counts(p, corners, degree):
    """Counts above base-field levels using the additive FFT over F_(p^degree).

    The coordinates start with the constant term. Use that term for the
    additive character and convert field elements to dual coordinates.
    """
    if degree not in (2, 3):
        raise ValueError("use a quadratic or cubic extension")
    q = p**degree
    shape = (p,)*degree
    # In these two degrees, absence of roots is equivalent to irreducibility.
    poly = next(c for c in product(range(p), repeat=degree)
                if c[0] and all((x**degree+sum(a*x**i for i, a in enumerate(c))) % p
                                for x in range(p)))
    points = np.indices(shape).reshape(degree, q)

    def multiply(x, y):
        z = np.zeros((2*degree-1, q), dtype=np.int64)
        for i in range(degree):
            for j in range(degree):
                z[i+j] += x[i]*y[j]
        for k in range(2*degree-2, degree-1, -1):
            for i, a in enumerate(poly):
                z[k-degree+i] -= z[k]*a
        return z[:degree] % p

    inv = np.zeros_like(points)
    inv[0] = 1
    power = points
    n = q-2
    while n:
        if n & 1:
            inv = multiply(inv, power)
        power = multiply(power, power)
        n //= 2
    basis = np.eye(degree, dtype=int)
    dual = np.array([multiply(points, v[:, None])[0] for v in basis])
    dual_inv = np.array([multiply(inv, v[:, None])[0] for v in basis])
    row = np.exp(2j*np.pi*inv[0]/p)
    row[0] = 0
    f = np.fft.ifftn(row.reshape(shape))*sqrt(q)
    H = np.prod([f[tuple(c*dual % p)] for c in corners], axis=0)
    spectrum = np.fft.fftn(H.reshape(shape))[tuple(dual_inv)]
    spectrum[0] = ((q-1)**3-(q*q-3*q+3))/q
    raw = np.fft.fftn(spectrum.reshape(shape))[tuple(dual[:, ::p**(degree-1)])]
    values = np.rint(raw.real).astype(np.int64)
    if np.max(abs(raw-values)) > 1e-4:
        raise ArithmeticError("extension field counts did not round")
    return values


def exterior_traces(p, corners):
    """Trace of exterior cube before Tate twist, by Newton's identities."""
    _, P, _ = fibres(p, np.array([corners]), trace(p), field_tables(p))
    traces = [P[0]-(p*p-4*p+11)]
    for m in (2, 3):
        q = p**m
        traces.append(extension_counts(p, corners, m)-(q*q-4*q+11))
    result = []
    for x, y, z in zip(*traces):
        x, y, z = int(x), int(y), int(z)
        value, rem = divmod(x**3-3*x*y+2*z, 6)
        if rem:
            raise ArithmeticError("nonintegral exterior cube trace")
        result.append(value)
    return result


def block_mean(x, length):
    """Cyclic forward averages at every starting level."""
    if not 1 <= length <= len(x):
        raise ValueError("need distinct shifts")
    prefix = np.cumsum(np.r_[0., x, x[:length-1]])
    return (prefix[length:]-prefix[:-length])/length


def covariance(x, y, length):
    return block_mean(x*y, length)-block_mean(x, length)*block_mean(y, length)


def profile(p, corners, length):
    f = trace(p)
    _, P, extra = fibres(p, np.array([corners]), f, field_tables(p))
    x = (P[0]-(p*p-4*p+11))/p
    x[0] = 0.
    x[extra[0] != 0] = 0.
    y = f[2*np.arange(p) % p]
    dx, dy = np.roll(x, -1)-x, np.roll(y, -1)-y
    C = covariance(x, y, length)
    values = [np.mean(dx*dy), np.mean(dx**4), np.mean(dy**4),
              np.mean((dx*dy)**2), np.mean(C), np.mean(C*C)*length**2/(length-1)]
    return [p, *corners, length, *[round(v, 9) for v in values]]


EXAMPLES = [(p, c, 11) for p in (631, 2003, 5003, 10007, 20011)
            for c in ((1, 4, 2, 3), (1, 12, 4, 9))]


if __name__ == "__main__":
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(["p", "a", "b", "c", "d", "length", "difference_pair",
                     "quartic_difference_fourth", "kl_difference_fourth",
                     "mixed_square", "covariance_mean", "second_over_prediction"])
    for args in EXAMPLES:
        writer.writerow(profile(*args))
