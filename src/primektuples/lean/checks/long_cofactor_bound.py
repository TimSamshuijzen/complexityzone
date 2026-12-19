"""Exact bounds used in LONG_COFACTOR.md. Python 3 and NumPy."""
from fractions import Fraction as F
import math
import numpy as np


def log_bounds(x, terms=1200):
    # log(x) = 2 atanh((x-1)/(x+1)), with a geometric tail.
    t = (x-1)/(x+1)
    assert 0 < t < 1
    scale = 10**20
    # Lower fixed-point partial sum. Each multiplication loses <1 unit.
    a = int(scale*t)
    total = 0
    for i in range(terms):
        total += a//(2*i+1)
        a = a*t.numerator**2//t.denominator**2
    low = F(2*total, scale)
    # Error from rounding a_i is <= i+1, hence <= 1 unit per division
    # in addition to the division's own rounding.
    tail = 2*t**(2*terms+1)/((2*terms+1)*(1-t*t))
    return low, low+F(4*terms, scale)+tail


def pi_bounds():
    def atan(q):
        s = sum(F((-1)**i, (2*i+1)*q**(2*i+1)) for i in range(16))
        return s, s+F(1, 33*q**33)
    a, b = atan(5)
    c, d = atan(239)
    return 16*a-4*d, 16*b-4*c


def overlap_lower(n=2048):
    # x=i/(2n), u=j/n at lower corners. Each entry is rounded down.
    scale = 10**9
    assert scale*n*n < 2**63
    total = 0
    j = np.arange(n, dtype=np.int64)
    for i in range(n):
        p = scale*i*n//(n*n-i*j)
        b = scale*(n*n-(i+1)*(j+1))//(2*(n*n-i*(n-j-1)))
        total += int(np.minimum(p, b).sum())
    return F(total, 2*scale*n*n)


def certify():
    beta = F(1000, 3501)
    M = F(".295")-beta
    a, b = log_bounds((F(".5")-beta)/F(".005"))
    low, high = F(".495")-beta+a/2, F(".495")-beta+b/2
    assert F("2.08") < low < high < F("2.1")
    a, b = log_bounds(F(5, 3))
    assert F(".45") < F(".2")+a/2 < F(".2")+b/2 < F(".46")
    assert log_bounds(F(2))[0] > F(".692")
    assert log_bounds(F(5, 3))[1] < F(".6")
    assert 40*F(".6")*F(".46") < 12*F(".5")*low-M
    assert 70*F(".5")*F(".45") > 12*F(".6")*high-M
    err = F(1, math.factorial(11))
    pi_lo, pi_hi = pi_bounds()
    assert pi_hi**2/12 < F(5, 6)
    model = M*(1-pi_lo**2/12)
    assert model < F(".001663009")
    assert F("2.56")*err*F(5, 6) < F(".000000054")
    assert F("1.33452899")+16*(F(".001663009")+F(".000000054")) < F("1.361138")
    overlap = overlap_lower()
    assert overlap > F(".19756")
    assert (12*F(".548")-2-err)*F("2.08") > F("9.518")
    assert 12*F(".548")*F("2.08")-M-(2+err)*F(".46") > F("9.518")
    assert F("9.518")*overlap > F("1.88")
    print("M, model upper, error upper, overlap integral lower, common mass lower")
    print(*(f"{float(x):.12f}" for x in (
        M, model, F("2.56")*err*F(5, 6), overlap, F("9.518")*overlap)))


if __name__ == "__main__":
    certify()
