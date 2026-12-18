"""Finite and rational checks for JOINT_FACTORS.md, independent of Lean."""
from collections import Counter
from cmath import exp
from fractions import Fraction as Q
from itertools import product
from math import expm1, gcd, isclose, log, pi


def phase(a, c):
    return exp(2j*pi*(a % c)/c)


def colours():
    supports = range(16)
    for a, b in product(supports, repeat=2):
        ways = sum((a & red) == a and not (b & red) for red in supports)
        assert ways * 2**(a.bit_count()+b.bit_count()) == (0 if a & b else 16)
    print("Coprimality by averaging over all colourings of four primes.")


def complete():
    # Compare both sides of the finite Fourier version of (5)-(7).
    # In particular allow common factors of v1, v2 and n.
    seen = set()
    for u1, u2, v1, v2, n in product((1, 2, 4), (1, 3, 4),
                                      (1, 3, 6), (1, 3, 5), (2, 3, 5)):
        r, s = u1*u2, v1*v2
        if gcd(r, n*s) != 1:
            continue
        c = n*s
        inv = pow(r, -1, c)
        units = [(z, pow(z, -1, c)) for z in range(c) if gcd(z, c) == 1]
        weights = [phase(t*t+2, c+1) for t in range(c)]
        transform = [sum(w*phase(-m*t, c) for m, w in enumerate(weights))/c
                     for t in range(c)]
        for k, l in ((1, 2), (3, 5), (u1*v1, u2*v2), (6, 9)):
            delta = k*u2*v2-l*u1*v1
            a = 12*delta
            seen.add((delta == 0, gcd(v1, v2) > 1, gcd(n, s) > 1))
            direct = 0j
            for m, mi in units:
                original = (Q(12*k*pow(m*u1, -1, n*v1), n*v1)
                            - Q(12*l*pow(m*u2, -1, n*v2), n*v2))
                assert (original-Q(a*mi*inv, c)) % 1 == 0
                direct += weights[m]*phase(original.numerator, original.denominator)
            kl = [sum(phase(t*inv*z+a*zi, c) for z, zi in units)
                  for t in range(c)]
            assert abs(kl[0]) <= gcd(a, c)+1e-10
            assert gcd(delta, s) <= gcd(k, v1)*gcd(l, v2)*gcd(v1, v2)**2
            assert abs(direct-sum(x*y for x, y in zip(kl, transform))) < 1e-9
    assert len(seen) == 8
    print("Joint phases, composite levels, finite completion and gcd bounds.")


def collisions():
    for u, v, f in ((1, 4, 5), (3, 1, 8), (2, 4, 9), (3, 4, 16)):
        inside = list(product(range(u, 2*u), range(v, 2*v), range(f, 2*f)))
        ratios = Counter(Q(k, i*j) for i, j, k in inside)
        triples = Counter(k*i*j for i, j, k in inside)
        assert sum(t*t for t in ratios.values()) == sum(t*t for t in triples.values())
        levels = Counter()
        for i, j, k in inside:
            for a, b, l in inside:
                levels[i*a, j*b, k*a*b-l*i*j] += 1
        assert sum(t for (_, _, d), t in levels.items() if not d) == sum(
            t*t for t in triples.values())
        # Bound squared norm over levels using multiplicity, then the
        # exact modulus of the frequency difference in each fibre.
        pairs = list(product(range(u, 2*u), range(v, 2*v)))
        mult = Counter((i*a, j*b) for (i, j), (a, b) in product(pairs, repeat=2))
        cost = 0
        for (i, j), (a, b) in product(pairs, repeat=2):
            modulus = (i*j)//gcd(i*j, a*b)
            limit = 1+(f-1)//modulus
            counts = Counter(k*a*b-l*i*j for k, l in product(range(f, 2*f), repeat=2))
            assert max(counts.values()) <= limit
            cost += mult[i*a, j*b]*limit*f*f
        assert sum(t*t for t in levels.values()) <= cost
    print("Product multiplicities, ratio counts and level norm checked.")


def separation():
    for p, b, h in ((35, 3, 2), (55, 7, 1), (100003*17, 1, 3)):
        q = p+2*h*b
        scale, step = p-1, b+1
        lam = 2*h*step/scale
        z, y = log(q/p)/lam, log(p/scale)
        assert isclose((p/scale)*expm1(lam*z)/lam, b/step)
        for xi, nu in ((1.2, 3.4), (-2.3, 0.1)):
            joined = exp(2j*pi*(xi*z+nu*y))
            split = (q**(2j*pi*xi/lam) * p**(-2j*pi*xi/lam)
                     * (p/scale)**(2j*pi*nu))
            assert abs(joined-split) < 1e-8
    print("Scaled log-ratio separation for the short step.")


def convolution():
    # Test (15) exactly, one prime valuation at a time in place of log.
    limit, cut = 400, 3
    divisors = [[] for _ in range(limit+1)]
    for d in range(1, limit+1):
        for n in range(d, limit+1, d):
            divisors[n].append(d)

    def conv(a, b):
        return [sum(a[d]*b[n//d] for d in divisors[n]) for n in range(limit+1)]

    one = [0]+[1]*limit
    unit = [0, 1]+[0]*(limit-1)
    mu = unit.copy()
    for n in range(2, cut+1):
        mu[n] = -sum(mu[d] for d in divisors[n] if d < n)
    rem = [x-y for x, y in zip(unit, conv(one, mu))]
    assert not any(rem[:cut+1]) and any(rem)
    partial = unit.copy()
    for _ in range(10):
        partial = [x+y for x, y in zip(unit, conv(rem, partial))]
    for p in (2, 3, 5, 11, 23):
        powers = [0]*(limit+1)
        n = p
        while n <= limit:
            powers[n] = 1
            n *= p
        valuation = conv(one, powers)
        assert conv(conv(valuation, mu), partial) == powers
    print("Truncated convolution with exact prime valuations.")


def budgets():
    maxima = [Q(0)]*3
    for x, beta, d, e, rho in product(map(Q, (".205", ".206")), map(Q, (".203", ".204")),
                                     map(Q, (".3939", ".3954", ".402")),
                                     map(Q, (".3939", ".3954", ".402")),
                                     map(Q, ("0", ".000001"))):
        g = d+e
        fmax = x+beta+g-1+Q(".00001")
        lo = max(Q(0), g-Q(".79075"))
        for f, tau in product((Q(0), fmax, fmax/2), (lo, Q(".01325"), Q(".0341"))):
            base = 1+x-beta+f+5*rho
            assert f <= x+tau and d+rho-e < x+tau
            costs = (base-(x+tau+f)/2, base-(x+d+rho)/2,
                     base+(x-g-rho+3*tau)/4-f/2+Q(7, 64)*max(0, d+rho-x-2*tau))
            assert costs[0] <= Q(".999885")
            assert costs[1] < Q(".93") and costs[2] <= Q(".99957")
            maxima = list(map(max, maxima, costs))
            assert base-(x+f)/2-Q(".045") < Q(".97")
            assert base-(x+f+Q(".0133"))/2 < Q(".99995")
            assert base-(x+f)/2-Q(".0066") <= Q(".99991")
            assert base+(x-g-rho)/4-min(f, x)/2+Q(7, 64)*(d+rho-x) < Q(".991")
            for u in (Q(0), tau, (x+tau)/2, x+tau):
                v = x+tau-u
                m, n = x+e-u, x+d+rho-v
                t = 2*v+n-m
                assert (u+t/2-n-f)/2 == (x-g-rho+3*tau)/4-f/2
                assert t-2*(u+v) == d+rho-e-x-tau
                assert n-2*u-v == d+rho-x-2*tau
        if g > Q(".7907"):
            alpha = g-Q(".7907")
            assert lo < alpha and alpha+Q(".020") < Q(".034")
            assert (4*x+6*alpha-g)/5 <= Q(".01996")
    print("Maximum repeated, Ramanujan and spectral exponents tested:",
          *(float(a) for a in maxima))


def selection():
    # Units of 1/10000 in the upper corner. In the first example
    # every qualifying selection uses pieces from both indices.
    def subsets(weights):
        values = {0}
        for a in weights:
            values |= {s+a for s in values}
        return values

    window = set(range(2193, 2401))
    first = [2060, 1940, 80, 2000]
    second = [2060, 2020, 1920, 80]
    assert not (subsets(first) | subsets(second)) & window
    assert 2220 in subsets(first+second) & window
    assert not subsets([2060, 2020, 2000]*2) & window
    # The combinatorial upper bound .01996 can be approached:
    # each whole slot has one large piece and a short piece.
    # Here s = .01988 and the smallest successful excess would
    # be .01325. No subset reaches the desired interval.
    tiny = [665, 665, 265, 265, 64, 64]
    big = [w-a for w, a in zip([20600, 20600, 20200, 20200, 20000, 20000], tiny)]
    assert sum(tiny) == 1988
    assert not subsets(tiny+big) & set(range(21925, 24011))
    # An entire independent ell slot and the extra piece fit (16).
    for ell, piece in product((1929, 2000), (340, 390)):
        assert 2193 <= ell+piece <= 2390
    assert 6*390 > 2060
    print("Two-sided selection, original gap and nearly extremal remainder.")


if __name__ == "__main__":
    colours()
    complete()
    collisions()
    separation()
    convolution()
    budgets()
    selection()
