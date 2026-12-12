"""Signed contributions on determinant lines of step p*ell*r.

Run python -B checks/short_lines.py from the Lean directory.
Finite U, Y and the edge are illustrative. No asymptotic log losses.
"""
import csv
from math import isqrt, log
import sys

import numpy as np
from numba import njit

from alignment import MIN_P
from determinant_lines import domains
from single_twist import character, MOD, icbrt
from survival import primes_through


def iroot(x, k):
    """Floor of the positive kth root, with exact comparisons."""
    a = int(x**(1/k)) if x.bit_length() < 1020 else 1 << ((x.bit_length()+k-1)//k)
    while a**k > x:
        a = ((k-1)*a+x//a**(k-1))//k
    while (a+1)**k <= x:
        a += 1
    return a


def thresholds(P):
    X = P*P
    # delta = 1/50, gamma = 1/100. Compare integer steps, even on boundaries.
    limits = np.array([iroot(X**99 * t**50, 100) for t in range(P+1)], dtype=np.int64)
    return iroot(X**51, 50), iroot(X**49, 100), limits


@njit
def packet(t, C, primes):
    """C = 0 encodes the edge correction, including the term at 1."""
    d = [1]
    mu = [1]
    lam = [0.]
    rem = t
    for q in primes:
        if q*q > rem:
            break
        if rem % q:
            continue
        length = len(d)
        power = 1
        while rem % q == 0:
            power *= q
            rem //= q
            for i in range(length):
                d.append(d[i]*power)
                mu.append(-mu[i] if power == q else 0)
                lam.append(log(q) if i == 0 else 0.)
    if rem > 1:
        for i in range(len(d)):
            d.append(d[i]*rem)
            mu.append(-mu[i])
            lam.append(log(rem) if i == 0 else 0.)
    loc = {a: i for i, a in enumerate(d)}
    weights = np.zeros(len(d))
    for i, a in enumerate(d):
        if a <= max(1, C) and mu[i]:
            for j, b in enumerate(d):
                if lam[j] and a*b > max(1, C) and t % (a*b) == 0:
                    weights[loc[a*b]] += mu[i]*lam[j]
    weights[loc[t]] -= lam[loc[t]]
    weights /= log(t)
    if C == 0:
        weights[0] = -1.
    expected = -lam[loc[t]]/log(t)
    for i, a in enumerate(d):
        if a <= C:
            expected += mu[i]
    if abs(weights.sum()-expected) > 1e-10:
        raise ArithmeticError("divisor identity")
    return d, weights, len(d) == 2


@njit
def row(p, last, h, U, Y, X, bound, cut, limits, primes, chi):
    # Four disjoint regions, in order of precedence.
    signed = np.zeros(4, dtype=np.complex128)
    mass = np.zeros(4)
    hits, twist = 0, 0.j
    residue = 1 if p % 3 == h % 3 else 5
    for n in range(p+(residue-p) % 6, last+1, 6):
        b = p*n+h
        if n % 5 == 0 or b % 5 == 0:
            continue
        phase = chi[n % MOD]
        left, a, x = packet(n, U, primes)
        right, c, y = packet(b, Y, primes)
        if x and y:
            hits += 1
            twist += phase
        for i, ell in enumerate(left):
            if a[i] == 0:
                continue
            for j, r in enumerate(right):
                if c[j] == 0:
                    continue
                step = p*ell*r
                if step <= X:
                    k = 0
                elif step <= bound:
                    k = 1
                elif r <= cut and step <= limits[min(p, r)]:
                    k = 2
                else:
                    k = 3
                w = a[i]*c[j]
                signed[k] += phase*w
                mass[k] += abs(w)
    return hits, twist, signed, mass


def experiment(P, side, pct=99):
    if P**4 >= 2**63:
        raise ValueError("p*ell*r may overflow int64")
    X = P*P
    primes = np.array(primes_through(P), dtype=np.int64)
    chi = character(0, 2, 2)
    limits = thresholds(P)
    rows = domains(P, side, pct)[0]
    rows = rows[rows[:, 0] > MIN_P]
    totals = np.zeros(14)
    for p, last in rows:
        p = int(p)
        U = 0 if 2*p > P else min(icbrt(p-1), P//p)
        Y = min(icbrt(p*p-3), isqrt(X//p))
        hits, twist, signed, mass = row(p, last, 2-4*side, U, Y, X, *limits, primes, chi)
        totals += [hits, abs(twist), *mass, *abs(signed), abs(signed[:3].sum()),
                   abs(signed.sum()), abs(twist-signed.sum()), abs(twist-signed[3])]
    return [P, ("CP", "PC")[side], pct, MIN_P, len(rows), int(totals[0]),
            *(f"{v:.10f}" for v in totals[1:])]


if __name__ == "__main__":
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(["P", "side", "pct", "p_above", "rows", "hits", "abs_twist",
                     "mass_long", "mass_cross", "mass_extra", "mass_tail",
                     "abs_long", "abs_cross", "abs_extra", "abs_tail", "abs_removed",
                     "abs_all", "transfer_error", "tail_error"])
    for P in (1009, 3163, 9973, 31607):
        for side in (0, 1):
            writer.writerow(experiment(P, side))
            sys.stdout.flush()
