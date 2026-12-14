"""Evaluate the three coefficients of the harmonic model in QUARTER_FACTORS.md."""
from math import log
from functools import lru_cache

from numpy.polynomial.legendre import leggauss

LOWER, UPPER = 0.571, 0.580
A, B = 0.161, 0.259


@lru_cache(maxsize=None)
def nodes(n):
    x, w = leggauss(n)
    return list(zip(x.tolist(), w.tolist()))


def integrate(f, a, b, order):
    mid, half = (b+a)/2, (b-a)/2
    return half*sum(w*f(mid+x*half) for x, w in nodes(order))


def two(w):
    return 2*log((w-B)/B)/w


def integrand(w, z, d):
    y = w-z-d
    return 2*log(y/(z-y))/(z*d*y)


def four(w, order, a=A):
    def inner(z):
        return integrate(lambda d: integrand(w, z, d), (w-z)/2, min(a, w-1.5*z), order)
    split = 2*(w-a)/3
    return integrate(inner, B, split, order) + integrate(inner, split, w/2, order)


def boundary(w, order):
    return integrate(lambda z: integrand(w, z, A), B, 2*(w-A)/3, order)


def biases(order=12):
    l, u = LOWER, UPPER

    def endpoint(f):
        return (1-u)*f(u)-(1-l)*f(l)+integrate(f, l, u, order)

    pair = endpoint(two)
    fixed = endpoint(lambda w: four(w, order))
    moving = integrate(lambda w: (1-w)*boundary(w, order), l, u, order)
    return pair, fixed, moving


if __name__ == "__main__":
    print("order,pair,four_fixed,four_moving,total,total_squared")
    for n in (4, 8, 12, 24):
        row = biases(n)
        print(n, *(f"{v:.14g}" for v in (*row, sum(row), sum(row)**2)), sep=",")
