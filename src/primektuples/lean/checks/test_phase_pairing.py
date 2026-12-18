"""Independent finite tests for PHASE_PAIRING.md."""
from cmath import exp
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import gcd, pi


def e(a, n):
    return exp(2j*pi*(a % n)/n)


@lru_cache(None)
def units(n):
    return [i for i in range(n) if gcd(i, n) == 1]


@lru_cache(None)
def divisors(n):
    return [i for i in range(1, n+1) if n % i == 0]


@lru_cache(None)
def mu(n):
    return 1 if n == 1 else -sum(mu(d) for d in divisors(n) if d < n)


def pairing():
    # Expand the primitive characters of cyclic unit groups explicitly.
    for d, root in ((5, 2), (7, 3), (9, 2), (11, 2), (14, 3), (25, 2), (27, 2)):
        n = len(units(d))
        group = [pow(root, i, d) for i in range(n)]
        assert len(set(group)) == n
        G, W = [0j]*n, [0j]*n
        direct = 0j
        for j in range(n):
            if any(all(j*i % n == 0 for i, x in enumerate(group) if (x-1) % r == 0)
                   for r in divisors(d) if r != d):
                continue
            gauss = sum(e(-i*j, n)*e(x, d) for i, x in enumerate(group))
            v = gauss**2/d
            assert abs(abs(v)-1) < 1e-10
            R = sum(e(j*i, n)*e(i*i, d+1) for i in range(n))
            direct += gauss*R/n
            for i in range(n):
                G[i] += v*gauss*e(i*j, n)/n
                W[i] += v.conjugate()*R*e(-i*j, n)/n
        paired = sum(a*b for a, b in zip(G, W))
        assert abs(paired-direct) < 1e-9
        centered = mean = 0j
        for t in range(n):
            a = [G[(i+t) % n]*G[i].conjugate() for i in range(n)]
            b = [W[(i+t) % n]*W[i].conjugate() for i in range(n)]
            av = sum(a)/n
            centered += sum((x-av)*y for x, y in zip(a, b))
            mean += av*sum(b)
        assert abs(centered+mean-abs(direct)**2) < 1e-8
    print("Opposite Gauss phases, exact centering and positive square verified.")


def lifts():
    # Compare two nested averages of residue classes with a single
    # reduced inverse phase, before cancellation in the divisor sums.
    seen = set()
    for q in range(2, 46):
        for d in divisors(q):
            c = q//d
            for n in divisors(d):
                a = d//n
                for m, H, k in product(units(q)[:2], (1, 4, 6), (1, 5, 12)):
                    actual = 0j
                    for y in units(d):
                        if (y-pow(m, -1, n)) % n:
                            continue
                        for z in units(q):
                            if (z-y) % d == 0:
                                actual += e(H*k*z, q)
                    result = 0j
                    for b, s in product(divisors(c), divisors(a)):
                        if gcd(b, d) != 1 or gcd(s, n) != 1:
                            continue
                        l, l2 = c//b, a//s
                        g = gcd(H, l)
                        gp = gcd(H//g, l2)
                        step = (l//g)*(l2//gp)
                        if k % step:
                            continue
                        B, D = b*s, c*a
                        assert q == D*n and D == step*B*g*gp
                        assert H*k == (H//g//gp)*(k//step)*l*l2
                        result += mu(b)*mu(s)*l*l2*e(
                            (H//g//gp)*(k//step)*pow(B*m, -1, n), n)
                        seen.add((gcd(a, n) > 1, gcd(H*k, q) > 1, B > 1))
                    assert abs(actual-result) < 1e-9
    # If a prime divides both a and n it cannot divide s, so it
    # divides l2 and every surviving H*k. Only six patterns are possible.
    assert seen == {(shared, nonunit, multiplier)
                    for shared, nonunit, multiplier in product((False, True), repeat=3)
                    if not shared or nonunit}
    print("Two successive unit lifts, including shared prime factors, verified.")


def inverses():
    for n, B, u, p, r in product(range(2, 20), (1, 2, 3, 5), (1, 4),
                                  (2, 3, 5), (2, 5, 7)):
        if gcd(B*u*p*r, n) > 1:
            continue
        direct = 5*pow(B*u*p, -1, n)-2*pow(B*u*r, -1, n)
        assert (direct-(5*r-2*p)*pow(B*p*r*u, -1, n)) % n == 0
    # Geometric frequency sum, additive Fourier restriction and reconstruction.
    for n, M in ((15, 17), (25, 13), (11, 30)):
        coeff = [e(m*m, M+2) if m % 3 else 0 for m in range(M)]
        hat = [sum(x*e(-j*m, M) for m, x in enumerate(coeff))/M for j in range(M)]
        keep = sorted(range(M), key=lambda j: -abs(hat[j]))[:4]
        assert sum(abs(hat[j]) for j in keep)**2 <= 4+1e-10
        vec = [sum(e(k*(4*pow(m, -1, n)*7+n), 7*n) for k in range(5, 10))
               if gcd(m, n) == 1 else 0j for m in range(M)]
        parts = [hat[j]*sum(x*e(j*m, M) for m, x in enumerate(vec)) for j in range(M)]
        assert abs(sum(parts)-sum(x*y for x, y in zip(coeff, vec))) < 1e-9
    print("Common level and additive Fourier reconstruction verified.")


def budgets():
    maxima = [Q(-1)]*3
    for x, eta, delta, rho, f in product(map(Q, (".205", ".206")),
                                         map(Q, (".3939", ".402")),
                                         map(Q, (".3939", ".402")),
                                         map(Q, ("0", ".000001")),
                                         map(Q, ("0", ".206", ".213", ".215"))):
        y, z = x+eta, x+delta+rho
        for d in map(Q, ("0", ".0132", ".04", ".17", ".23")):
            for b in (Q(0), d/2, d):
                ff, t, n, r = f+b-d, z-d-eta, z-d, b+2*x
                assert ff+n/2 < y and ff < n
                assert d+n+2*(y+ff)-2*(b+y+f+z) == -z-2*d
                assert -2*d-x-ff == -x-f-d-b
                spectral = (-2*d+b+x+t/2-n-ff
                            + max(Q(0), ff-x)/2 + max(Q(0), t-r)/2
                            + max(Q(0), ff+x-r)/2 + Q(7, 32)*max(Q(0), n-r))
                assert spectral+x+f < Q("-.030")
                harmonic = Q(".1575")-2*d+max(-n, n-2*y)+f+x
                assert harmonic < Q("-.0132")
                maxima = list(map(max, maxima, (spectral+x+f, harmonic, ff+n/2-y)))
    assert Q(".206") + Q(".0132") - Q(".213") == 2*Q(".0031")
    print("Spectral, harmonic and interval exponents:", *(float(z) for z in maxima))


if __name__ == "__main__":
    pairing()
    lifts()
    inverses()
    budgets()
