"""Independent finite checks for DIRICHLET_BOUNDS.md. No analytic input."""
from cmath import exp
from fractions import Fraction as Q
from itertools import product
from math import gcd, pi, prod


def roots(a, n):
    return exp(2j*pi*(a % n)/n)


def units(n):
    return [i for i in range(n) if gcd(i, n) == 1]


def divisors(n):
    return [i for i in range(1, n+1) if n % i == 0]


def lattice():
    # Lattice samples grouped by residue give an integral of step functions.
    # Integrate each residue over the union of its full starting cells.
    weights = [(i**3 + 7*i + 3) % 17 for i in range(500)]
    for w, length in product((1, 2, 6, 10, 15, 30), (1, 2, 7)):
        h = length*w
        mean = Q(h, len(units(w)))
        total, integrated = Q(0), Q(0)
        for a in units(w):
            starts = [n for n in range(53, 161) if n % w == a]
            for n in starts:
                total += (sum(weights[n+w:n+h+1:w])-mean)**2
            for y in range(starts[0], starts[-1]+w):
                integrated += (sum(weights[j] for j in range(y+1, y+1+h)
                                   if j % w == a)-mean)**2
        assert integrated == w*total
    print("Starting-residue integration and the factor W agree.")


def anchor():
    weights = [int(gcd(i, 30) == 1)*(1+i % 11) for i in range(500)]
    for w, length, u, first in product((10, 30), (4, 7), (1, 3), (0, 1)):
        lo, hi = 100, 145
        def term(m, i, start, stop):
            return weights[m+w*i]*prod(
                sum(weights[m+h+w*j] for j in range(start, stop))
                for h in (2, 6))
        target = u*sum(term(n, 0, first, first+length) for n in range(lo, hi+1))
        actual = sum(term(m, i, first+i, first+length+i)
                     for i in range(u) for m in range(lo-w*i, hi-w*i+1))
        lower = sum(term(m, i, first+u, first+length)
                    for m in range(lo, hi-w*u+1) for i in range(u))
        upper = sum(term(m, i, first, first+length+u)
                    for m in range(lo-w*u, hi+1) for i in range(u))
        assert lower <= actual == target <= upper and target > 0
    print("Anchor translation, both endpoint conventions and boundary bands agree.")


def character_checks():
    for d, g in ((5, 2), (7, 3), (9, 2), (14, 3), (25, 2), (27, 2), (41, 6)):
        n = len(units(d))
        group = [pow(g, i, d) for i in range(n)]
        assert set(group) == set(units(d))
        # Character j is trivial on the kernel of reduction modulo k.
        cond = [min(k for k in divisors(d)
                    if all(i*j % n == 0 for i, a in enumerate(group)
                           if (a-1) % k == 0)) for j in range(n)]
        for cutoff in range(1, d+1):
            count = sum(d > k*cutoff for k in cond)
            assert count <= sum(d//v for v in divisors(d) if v > cutoff)
        for j, k in enumerate(cond):
            for m in range(d):
                coeff = sum(roots(-j*i, n)*roots(m*a, d)
                            for i, a in enumerate(group))
                if (d//gcd(m, d)) % k:
                    assert abs(coeff) < 1e-10
                if gcd(m, d) == 1:
                    assert abs(coeff)**2 <= k+1e-9
        # Maximal coherence despite constant absolute Fourier coefficients.
        for t in (0, 1, n-1):
            def pairing(start):
                return sum(roots(2*a, d) * abs(sum(roots(j*(i-t), n)
                           for j in range(start, n)))**2
                           for i, a in enumerate(group))/n**2
            assert abs(pairing(0)-roots(2*group[t], d)) < 1e-10
            assert abs(pairing(0)-pairing(1)) <= 2/n**.5
    print("Conductors, nonunits, Gauss factors and coherent phases checked.")


def budgets():
    for x, eta, delta, rho in product(map(Q, (".205", ".206")),
                                       map(Q, (".3939", ".402")),
                                       map(Q, (".3939", ".402")),
                                       map(Q, ("0", ".000001"))):
        z = x+delta+rho
        j = (z+eta-rho-Q(".0132"))/2
        assert Q(".4898") <= j <= Q(".4984")
        for c, f in product(map(Q, ("0", ".0133")), map(Q, ("0", ".213", ".215"))):
            for b in (Q(0), c/2, c):
                coord = -2*b-(z-c)+(x+eta)+(f+b-c+rho)-2*(x+eta+z+f)
                assert z+2*j+coord == -z-x-f-Q(".0132")-b
    print("Sparse selection exponents and the small periodic twist cost agree.")


if __name__ == "__main__":
    lattice()
    anchor()
    character_checks()
    budgets()
