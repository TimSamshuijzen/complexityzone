"""Rigorous integral bounds in SHORT_PAIRS.md by polynomial integration."""
from fractions import Fraction as F
from math import lcm, prod
import numpy as np


def triple(x, z):
    h = 2*(1+x)*(2+x)
    b = 2+x+x*z
    c = (1+x)*(2+x-x*z)
    return 3*((x*b)**2+b*b+c*c)-h*h, (6*(1+x), 1+x, 2+x, b, 2+x-x*z)


def star(x, v, z):
    y = (1-x)*v
    q = 3+x+y
    c, d = q-z*(1+x+y), q-z*(1+x-y)
    return z*(q-4*x*z)*(1-x), (q, c, d)


def triangle(x, y, z):
    q = 2+x-x*y
    c, d = q-z*(1+x-x*y), q-z*x*y
    return 2*(x*z*z+(1+x)*z*c)-3*x*z*y*q, (2*q, c, d)


def small_triple(x, z):
    b = 2+x+x*z
    c = (1+x)*(2+x-x*z)
    return ((b*(1-x))**2, (c-b)**2), (4*(1+x), 1+x, 2+x, b, 2+x-x*z)


def small_triangle(x, y, z):
    q = 2+x-x*y
    c, d = q-z*(1+x-x*y), q-z*x*y
    return ((z*(1-x))**2, (c-z)**2), (4*q, c, d)


def integrator(n, degree):
    """Integer matrix of cell means on the Lagrange basis, with a common scale."""
    rows = []
    for j in range(degree+1):
        p = [F(1)]
        for k in range(degree+1):
            if k != j:
                p = [(a-k*b)/(j-k) for a, b in zip([0]+p, p+[0])]
        rows.append([sum(c*((r+1)**(i+1)-r**(i+1))/((i+1)*n**i)
                         for i, c in enumerate(p)) for r in range(n)])
    scale = lcm(*(c.denominator for row in rows for c in row))
    return np.array([[int(scale*c) for c in row] for row in rows], dtype=object).T, scale


def bound(fn, dims, degree, n):
    # All data use Python integers or exact fractions, including NumPy's object arrays.
    matrix, den = integrator(n, degree)
    p, fs = fn(*np.ix_(*[np.arange(degree+1, dtype=object)]*dims))
    q = prod(fs)

    def integrate(data):
        for _ in range(dims):
            data = np.tensordot(data, matrix, axes=(0, 1))
        return data

    # Each separate denominator factor is affine in each coordinate.
    axis = np.array([F(i, n) for i in range(n+1)], dtype=object)
    _, factors = fn(*np.ix_(*[axis]*dims))
    lo = hi = scale = 1
    for factor in factors:
        s = lcm(*(f.denominator for f in factor.flat))
        low = high = np.array([int(f*s) for f in factor.flat], dtype=object).reshape(factor.shape)
        for k in range(dims):
            if low.shape[k] != 1:
                low = np.minimum(low.take(range(n), k), low.take(range(1, n+1), k))
                high = np.maximum(high.take(range(n), k), high.take(range(1, n+1), k))
        assert np.all(low > 0)
        lo, hi, scale = lo*low, hi*high, scale*s
    # 1/q <= (l+h-q)/(l*h). Round up separately in each cell.
    mesh = 10**12
    div = lo*hi*den**dims
    # Integral of a minimum is bounded by the minimum of the two cell integrals.
    num = None
    for poly in p if isinstance(p, tuple) else (p,):
        poly = np.broadcast_to(poly, q.shape)
        mp, mpq = integrate(poly), integrate(poly*q)
        assert np.all(mp >= 0)
        up = scale*((lo+hi)*mp-scale*mpq)
        num = up if num is None else np.minimum(num, up)
    return F(int(((mesh*num+div-1)//div).sum()), mesh*n**dims)


if __name__ == "__main__":
    # Degrees for P*Q are at most 9 in the first case, 5 in the other two.
    values = (bound(triple, 2, 9, 64), bound(star, 3, 5, 32), bound(triangle, 3, 5, 32))
    total = sum(values)
    print("Triple, star, triangle, total, negative cap")
    print(*(f"{float(x):.9f}" for x in (*values, total, 4*total/5)))
    assert all(v < F(cap) for v, cap in zip(
        values, ("0.04833228", "0.02549407", "0.11815883")))
    assert 4*total/5 < F("0.1536")
    t, r = bound(small_triple, 2, 9, 128), bound(small_triangle, 3, 5, 48)
    upper, lower = 4*t/5+5*r/6, 5*t/6+4*r/5
    print("Closest pair triple, triangle, upper error, lower error")
    print(*(f"{float(x):.9f}" for x in (t, r, upper, lower)))
    assert t < F("0.00170989") and r < F("0.00254655")
    assert upper < F("0.003491") and lower < F("0.003463")
    assert t+r < F("0.004257")
    assert F("1.361138")-16*F("0.003491") == F("1.305282")
