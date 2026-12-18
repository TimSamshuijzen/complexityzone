"""Independent finite and rational checks for DUAL_WINDOWS.md."""
from collections import Counter
from cmath import exp
from fractions import Fraction as Q
from itertools import product
from math import gcd, pi


def e(a, c):
    return exp(2j*pi*(a % c)/c)


def completion():
    # Test the dual projection with an arbitrary mask, including shared
    # factors of the character and the Kloosterman modulus.
    for q, r, k in ((5, 1, 2), (6, 2, 1), (9, 1, 3), (4, 3, 5)):
        c = 2*r*q
        grid = list(product(range(c), repeat=2))
        w = {(u, v): e(2*u*u+v, c+1)*(v+1)/c for u, v in grid}
        kernel = {(u, v): (e(4*k*pow(u*v, -1, q), q)
                            if gcd(u*v, c) == 1 else 0) for u, v in grid}
        # Successive transformations implement the tensor product DFT.
        def transform(f, sign):
            h = {(a, v): sum(f[u, v]*e(sign*a*u, c) for u in range(c))
                 for a, v in grid}
            return {(a, d): sum(h[a, v]*e(sign*d*v, c) for v in range(c))
                    for a, d in grid}
        wh = transform(w, -1)
        kh = transform(kernel, 1)
        direct = sum(kernel[i]*w[i] for i in grid)
        assert abs(direct-sum(kh[i]*wh[i] for i in grid)/c**2) < 1e-9
        cut = {(a, d): wh[a, d]*e(a*d, c) if (a+2*d) % 4 == 0 else 0
               for a, d in grid}
        lifted = transform(cut, 1)
        assert abs(sum(kernel[i]*lifted[i]-cut[i]*kh[i] for i in grid)/c**2) < 1e-9
        assert abs(sum(abs(lifted[i]/c**2)**2-abs(cut[i]/c)**2
                       for i in grid)) < 1e-9
        for a, d in grid:
            left, right = 1/(1+a), 1/(1+d)
            assert abs(left+right-left*right+(1-left)*(1-right)-1) < 1e-12
    print("Two-variable completion, nonseparable masks and Parseval verified.")


def repetitions():
    for scale, freq in ((1, 4), (5, 11), (11, 5), (9, 18)):
        us = range(scale, 2*scale)
        ks = range(freq, 2*freq)
        b = {u: Q((u*u+5) % 13, 12) for u in us}
        counts = Counter(k*u for k, u in product(ks, us))
        masses = Counter()
        for u, k in product(us, ks):
            masses[k*u] += b[u]
        left = sum(b[u]*b[v] for u, v, k, l in product(us, us, ks, ks)
                   if k*v == l*u)
        assert left == sum(x*x for x in masses.values())
        assert left <= max(counts.values())*freq*sum(x*x for x in b.values())
    print("Weighted repeated products checked including unequal pairs.")


def gram():
    # Integer twists on a small grid. The exact counting analogue
    # of the integral operator has the same row sum bound.
    us, vs = range(5, 10), range(7, 14)
    grid = list(product(us, vs))
    ts, ss = range(-3, 4), range(-4, 5)
    params = list(product(ts, ss))
    a = {(u, v): e(u*v, 11) for u, v in grid}
    def entries(x, y, t):
        return sum((x/y)**(1j*i) for i in t)
    row1 = max(sum(abs(entries(u, v, ts)) for v in us) for u in us)
    row2 = max(sum(abs(entries(u, v, ss)) for v in vs) for u in vs)
    total = sum(abs(sum(a[u, v]*u**(1j*t)*v**(1j*s) for u, v in grid))**2
                for t, s in params)
    combined = sum(a[u, v]*a[x, y].conjugate()*entries(u, x, ts)*entries(v, y, ss)
                   for (u, v), (x, y) in product(grid, repeat=2))
    assert abs(total-combined) < 1e-8
    assert total <= row1*row2*sum(abs(z)**2 for z in a.values())+1e-8
    print("Two-coordinate Gram identity and operator bound checked.")


def budgets():
    maxima = [Q(-1)]*4
    for x, d, eta, rho, f in product(map(Q, (".205", ".206")),
                                    map(Q, (".3939", ".402")),
                                    map(Q, (".3939", ".402")),
                                    map(Q, ("0", ".000001")),
                                    map(Q, ("0", ".206", ".215"))):
        z, g = x+d+rho, d+eta
        target = -(x+f)/2-Q(".0066")
        assert Q(".008")-z/2 < target
        for b in (Q(".1929"), Q(".201"), x):
            alpha = x-b+Q(".0133")
            assert -(alpha+b+f)/2 == target-Q(".00005")
            gram_cost = ((5*b-2*x-g-rho)/4+max(Q(0), f-b)/2
                         + Q(7, 64)*max(Q(0), z-2*b))
            assert gram_cost < Q("-.015")
            for i, j in product(map(Q, ("0", ".015", ".05", ".2")),
                                map(Q, ("0", ".01", ".21"))):
                w, y = x+Q(".0213")-i, x+eta+alpha+Q(".008")-i-j
                cost = (Q(".008")-i-j+(3*w-y-z)/4-f/2 + max(Q(0), f-w)/2
                        + max(Q(0), z-y-w)/4 + Q(7, 64)*max(Q(0), z-2*w))
                margin = (Q(".0146")+(3*x-g-rho+Q(".0426"))/4
                          + Q(7, 64)*(d+rho-x-Q(".0426")) - Q(9, 32)*i-j/2)
                assert cost-target <= margin < Q("-.001")
                maxima[0] = max(maxima[0], cost-target)
            maxima[1] = max(maxima[1], gram_cost)
        if g > Q(".7907"):
            assert (4*x+5*g-6*Q(".7907"))/5 <= Q(".01996")
        for beta in map(Q, (".203", ".204")):
            freq = x+beta+g-1+Q(".00001")
            base = 1+x-beta+freq+5*rho
            diag = base-(x+freq)/2-Q(".0066")
            local = base-(x+freq+max(Q(0), g-Q(".7907")))/2
            assert diag <= Q(".99991") and local <= Q(".99986")
            maxima[2] = max(maxima[2], diag)
            maxima[3] = max(maxima[3], local)
    assert 2*Q(".0066")-2*Q(".0134") == Q("-.0136")
    # Replacing the shorter endpoint frequency by the step parameter.
    x, beta, b = Q(".206"), Q(".203"), Q(".202")
    assert x-b+Q(".0133")-(x-beta) == Q(".0143")
    for a, c in product(map(Q, ("0", ".001", ".004", ".0134")), repeat=2):
        result = a+c+max(Q(0), x-beta-min(a, c))
        assert result == max(a+c, a+x-beta, c+x-beta)
    print("Spectral margins and restored exponents:", *(float(z) for z in maxima))


if __name__ == "__main__":
    completion()
    repetitions()
    gram()
    budgets()
