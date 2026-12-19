"""Independent gcd checks for the oriented prime steps and normalization."""
from fractions import Fraction as Q
from math import exp, gcd, isclose

import numpy as np

from correlation_flow import comparisons, counts, cutoff_index, model, smaller_singles


def starts(y, X, H, modulus):
    return {a for a in range(y, y + X)
            if all(gcd(a+h, modulus) == 1 for h in H)}


def verify(X, H):
    ps, B, A, hits = counts(X, H, block=29)
    M = model(X, H, ps, B, exact=True)
    modulus = 1
    old = set(range(X))
    rho1 = rhoH = Q(1)
    first = None
    signed = Q(0)
    for i, p in enumerate(ps):
        new = starts(0, X, H, modulus*p)
        assert len(new) == A[i+1]
        assert len(starts(0, X, [0], modulus*p)) == B[i+1]
        remaining = old - new
        for j, h in enumerate(H):
            deleted = {a for a in remaining if (a+h) % p == 0}
            assert len(deleted) == hits[j, i]
            remaining -= deleted
            if p > max(H):
                rs = {p*r-h for r in range((h+p-1)//p, (X+h+p-1)//p)
                      if gcd(r, modulus) == 1
                      and all(gcd(p*r-h+t, modulus) == 1 for t in H if t != h)}
                assert rs == deleted
                turned = {(t-h)*pow(p, -1, modulus) % modulus for t in H}
                lo, hi = (h+p-1)//p, (X+h+p-1)//p
                assert {p*r-h for r in starts(lo, hi-lo, turned, modulus)} == deleted
                if i:
                    assert smaller_singles(X, h, ps, B, i) == (
                        hi-lo, len(starts(lo, hi-lo, [0], modulus)))
                if modulus <= 210:
                    assert len(starts(0, modulus, H, modulus)) == len(
                        starts(0, modulus, turned, modulus))
        assert not remaining
        rhoH *= 1 - Q(len({h % p for h in H}), p)
        rho1 *= 1 - Q(1, p)
        C = Q(int(A[i+1]), 1) / M[i+1]
        assert C == (int(A[i+1])/(X*rhoH)) / (int(B[i+1])/(X*rho1))**len(H)
        if p > max(H):
            if first is None:
                first = i
            loss = int(hits[:, i].sum())
            drop = M[i] - M[i+1]
            assert drop >= 0
            before = int(A[i]) / M[i]
            assert M[i]*(before-C) == loss - drop*C
            signed += loss - drop
            assert signed == int(A[first]) - M[first] - M[i+1]*(C-1)
        old = new
        modulus *= p
    for u in map(Q, ("2", "2.25", "2.5", "3", "4", "5")):
        assert cutoff_index(ps, X, u) == sum(
            p**u.numerator <= X**u.denominator for p in ps)


def test_flow():
    for X in (48, 49, 50, 125, 1024, 2503):
        for H in ([0], [1], [0, 2], [2, 0], [1, 7], [0, 2, 6], [0, 2, 6, 8]):
            verify(X, H)


def test_intervals():
    for y, after in ((70, 1), (190, 2)):
        for H, n in (([0], 5), ([0, 2], 2)):
            assert len(starts(y, 14, H, 30)) == n
            for h in (0, 2):
                lo, hi = (y+h+6)//7, (y+h+14+6)//7
                assert hi-lo == 2 and len(starts(lo, 2, H, 30)) == 1
        for h in (0, 2):
            assert len(starts(y+h, 14, [0], 30) - starts(y+h, 14, [0], 210)) == 1
        assert len(starts(y, 14, [0, 2], 210)) == after


def test_unit_constant():
    """Numerical cross-check of (15) by integrating the delay equation."""
    n = 20_000
    c = exp(-np.euler_gamma)
    t = np.arange(n, 12*n + 1)/n
    omega = np.empty_like(t)
    omega[:n+1] = 1 / t[:n+1]
    for j in range(n, 11*n, n):
        area = np.cumsum(omega[j-n:j] + omega[j-n+1:j+1])/(2*n)
        omega[j+1:j+n+1] = (t[j]*omega[j] + area) / t[j+1:j+n+1]
    integrand = (t+1)*(omega-c)
    integral = (integrand[1:]+integrand[:-1]).sum()/(2*n)
    assert abs((4*c*c - 2*c*integral) - (2*c - c*c/2)) < 1e-7


def test_orientations():
    modulus, mean = 6, Q(1)
    for p in (5, 7, 11, 13, 17, 19, 23):
        baseline = Q(len(starts(0, 6, [0, 2], 6)), len(starts(0, 6, [0], 6)))
        for q in (5, 7, 11, 13, 17, 19):
            if q < p:
                baseline *= Q(q-2, q-1)
        for r in range(1, 2001):
            if gcd(r, modulus) != 1:
                continue
            n = p*r
            partner = n-2 if n % 3 == 1 else n+2
            both = sum(gcd(n+i, modulus) == 1 for i in (-2, 2))
            assert both - 2*baseline == int(gcd(partner, modulus) == 1) - mean
        mean *= Q(p-2, p-1)
        modulus *= p


def test_units():
    X = 1001
    for H in ([0], [0, 2], [1, 7], [0, 2, 6], [0, 2, 6, 8]):
        ps, B, _, _ = counts(X, H)
        first = next(i for i, p in enumerate(ps) if p > max(3, max(H)))
        _, uniform = comparisons(X, H, ps, B, model(X, H, ps, B), first)
        modulus = 1
        for i, p in enumerate(ps):
            if modulus > 210:
                break
            if i >= first:
                units = starts(0, modulus, [0], modulus)
                total = 0
                for h in H:
                    lo, hi = (h+p-1)//p, (X+h+p-1)//p
                    for v in units:
                        offsets = {(t-h)*v % modulus for t in H}
                        total += len(starts(lo, hi-lo, offsets, modulus))
                assert isclose(total/len(units), uniform[i], rel_tol=1e-14)
            modulus *= p


if __name__ == "__main__":
    test_flow()
    test_intervals()
    test_units()
    test_unit_constant()
    test_orientations()
    print("42 prefix tests, interval comparison, unit averages, quadrature and orientations passed")
