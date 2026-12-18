"""Finite checks for THREE_PRIME_INDICES.md. No analytic estimates assumed."""
from collections import Counter
from cmath import exp
from fractions import Fraction as Q
from itertools import product
from math import gcd, pi


def phase(a, c):
    return exp(2j*pi*(a % c)/c)


def reciprocity():
    hits = 0
    for p, b, h in ((11, 6, 1), (17, 5, 2), (23, 9, 2), (13, 3, 1)):
        v = p+2*b*h
        for r, d, e, k in product((1, 2, 3), (5*7, 7*13), (11*19, 3*17), (1, -3, v)):
            m, n = r*v*d, p*e
            if gcd(m, n) != 1:
                continue
            before = Q(-4*h*k*pow(m, -1, n), n)+Q(2*k, b*d*r*n)
            after = Q(4*h*k*pow(n, -1, m), m)+Q(2*k, b*d*r*v*e)
            assert (after-before) % 1 == 0
            if k % v == 0:
                assert (Q(k*pow(n, -1, m), m)
                        - Q((k//v)*pow(n, -1, r*d), r*d)) % 1 == 0
            hits += 1
    assert hits > 15
    print(f"{hits} reciprocity and frequency reduction checks.")


def complete():
    # Compare the square before regrouping with the complete finite
    # Fourier expansion, including repeated primes and composite moduli.
    examples = 0
    for r, d, v, w in product((1, 2), (2, 3, 5), (3, 5), (3, 5)):
        c = r*d*v*w
        weights = [phase(t*t+2, c+1) for t in range(c)]
        units = [(n, pow(n, -1, c)) for n in range(c) if gcd(n, c) == 1]
        transform = [sum(z*phase(-n*t, c) for n, z in enumerate(weights))/c
                     for t in range(c)]
        for k, l in ((1, 1), (2, 3), (v, w), (5, 2)):
            a = 4*(k*w-l*v)
            direct = 0j
            for n, inv in units:
                value = (phase(4*k*pow(n, -1, r*d*v), r*d*v)
                         * phase(-4*l*pow(n, -1, r*d*w), r*d*w))
                assert abs(value-phase(a*inv, c)) < 1e-12
                direct += weights[n]*value
            kl = [sum(phase(t*n+a*inv, c) for n, inv in units) for t in range(c)]
            assert abs(kl[0]) <= gcd(a, c)+1e-10
            assert abs(direct-sum(x*y for x, y in zip(kl, transform))) < 1e-9
            examples += 1
    print(f"{examples} complete Fourier and Kloosterman identities.")


def fibres():
    ps = (11, 13, 17, 19)
    for F in (3, 11, 17, 32, 63):
        masses = {}
        for v, w in product(ps, repeat=2):
            q = 6*v*w
            assert masses.setdefault(q, sorted((v, w))) == sorted((v, w))
            counts = Counter()
            for k, l in product(range(F, 2*F), repeat=2):
                if k % v == 0 or l % w == 0:
                    continue
                a = k*w-l*v
                assert (a == 0) == (v == w and k == l)
                if a:
                    counts[a] += 1
                    if v != w:
                        assert gcd(a, v*w) == 1
            bound = F if v == w else 1+(F-1)//v
            assert all(num <= bound for num in counts.values())
            assert sum(num*num for num in counts.values()) <= F**2*bound
    print("Level multiplicities, collisions and difference fibres verified.")


def budgets():
    # All exponents are exact rationals. Sample the natural-length
    # endpoint and both sides of the transitions in the maximum terms.
    spectral = ramanujan = multiple = diagonal = low = Q(0)
    grid = list(map(Q, [".187", ".19", ".20", ".25", ".32", ".388",
                        ".3939", ".3949", ".3954", ".399", ".402"]))
    for a, b, d, e in product((205, 206), (203, 204), grid, grid):
        x, y, rho = Q(a, 1000), Q(b, 1000), Q(1, 10**6)
        g = d+e
        top = x+y+g-1+Q(".00001")
        for f in (Q(0), Q(".063"), Q(".1999"), 2*y-x-Q(".0001"), x, top):
            if not 0 <= f <= top:
                continue
            base = 1+x-y+f+5*rho
            t = rho+x+d-e
            loss = (rho+t)/4-(d+f)/2+max(0, f-x)/2
            loss += max(0, t-rho-2*x)/4 + Q(7, 64)*max(0, d-x)
            spectral = max(spectral, base+loss)
            ramanujan = max(ramanujan, base-(d+x)/2)
            if g >= Q(".7878"):
                assert 2*loss+x+f < -Q(".025")
                assert f-d < -Q(".025")
            if f >= x:
                multiple = max(multiple, base-x+max(f-x-d, rho+d-x-e)/2)
            repeated = base-(x+f)/2
            if g <= 1+y-2*x-Q(".0002"):
                diagonal = max(diagonal, repeated)
            if f <= 2*y-x-Q(".0001"):
                low = max(low, repeated)
    assert spectral < Q(".991") and ramanujan < Q(".913")
    assert multiple < Q(".93") and diagonal <= Q(".99991")
    assert low == Q(".999955")
    assert 2*(Q(".202")+Q(".1929")) < Q(".7908")
    print("Sampled spectral, repeated and low-frequency exponents:",
          *(float(z) for z in (spectral, diagonal, low)))


if __name__ == "__main__":
    reciprocity()
    complete()
    fibres()
    budgets()
