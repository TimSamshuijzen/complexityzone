"""Small exact and floating checks of CONDUCTOR_BANDS.md, independent of Lean."""
from cmath import exp
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import gcd, pi


def e(a, q):
    return exp(2j*pi*(a % q)/q)


@lru_cache(None)
def units(q):
    return [i for i in range(q) if gcd(i, q) == 1]


def divisors(q):
    return [d for d in range(1, q+1) if q % d == 0]


def mu(d):
    return 1 if d == 1 else -sum(mu(b) for b in divisors(d) if b < d)


def avg(q, n, f, u):
    vals = [f[i] for i in units(q) if (i-u) % n == 0]
    return sum(vals)/len(vals)


def primitive(q, f):
    return {u: sum(mu(q//n)*avg(q, n, f, u) for n in divisors(q))
            for u in units(q)}


def lifts():
    # Allow repeated primes, divisors b sharing factors with c/b,
    # nonunit frequencies, and the trivial modulus.
    for q in range(1, 50):
        for a in (1, 4, 9, 12, 35, q):
            f = {u: e(a*u, q) for u in units(q)}
            for m in units(q)[:4]:
                z = pow(m, -1, q)
                recovered = 0j
                for n in divisors(q):
                    c = q//n
                    val = 0j
                    for b in divisors(c):
                        l = c//b
                        if gcd(b, n) == 1 and a % l == 0:
                            val += mu(b)*l*e((a//l)*pow(b*m, -1, n), n)
                    val *= len(units(n))/len(units(q))
                    assert abs(val-avg(q, n, f, z)) < 1e-10
                    recovered += sum(mu(n//d)*avg(q, d, f, z) for d in divisors(n))
                assert abs(recovered-f[z]) < 1e-10
    print("Lifts and exact conductor reconstruction, including prime powers.")


def transform(q, f, sign):
    # Positive sign maps a function of T/(u v) to a function of T a j.
    return {z: sum(f[z*pow(x*y, -1, q) % q]*e(sign*(x+y), q)
                   for x, y in product(units(q), repeat=2))/q
            for z in units(q)}


def bands():
    for q in (3, 4, 5, 7, 8, 9, 12, 15, 16, 20, 25, 27):
        U = units(q)
        f = {t: e(t, q) for t in U}
        p = primitive(q, f)
        G = transform(q, p, 1)
        raw = primitive(q, transform(q, f, 1))
        assert max(abs(raw[t]-G[t]) for t in U) < 1e-10
        assert abs(sum(abs(v)**2 for v in p.values()) -
                   sum(abs(v)**2 for v in G.values())) < 1e-9
        # The adjoint conjugates the phase AND reverses the unit shift.
        def adjoint(h):
            return {z: sum(h[z*x*y % q]*e(-x-y, q)
                           for x, y in product(U, repeat=2))/q for z in U}
        recovered = adjoint(primitive(q, G))
        assert max(abs(p[t]-recovered[t]) for t in U) < 1e-10
        pair_grid = product(range(min(7, q)), repeat=2)
        for a, j in pair_grid:
            actual = sum(p[pow(x*y, -1, q)]*e(a*x+j*y, q)
                         for x, y in product(U, repeat=2))/q
            assert abs(actual-G.get(a*j % q, 0)) < 1e-10
        pieces = []
        for residue in range(3):
            part = {t: G[t] if t % 3 == residue else 0j for t in U}
            inv = adjoint(primitive(q, part))
            assert sum(abs(v)**2 for v in inv.values()) <= 1e-9+sum(
                abs(v)**2 for v in part.values())
            pieces.append(inv)
        assert max(abs(sum(h[t] for h in pieces)-p[t]) for t in U) < 1e-9
        # Exact kernel correlation and separation of its mean.
        w = {t: e(t*t+2, q+1) for t in U}
        total = 0j
        for r in U:
            pairs = {t: G[r*t % q]*G[t].conjugate() for t in U}
            corr = sum(pairs.values())
            exact = Q(q, len(U))*sum(mu(q//n)*len(units(n))
                                    for n in divisors(q) if (r-1) % n == 0)
            assert abs(corr-exact) < 1e-9
            total += sum((pairs[t]-corr/len(U))*w[r*t % q]*w[t].conjugate() for t in U)
            total += corr/len(U)*sum(w[r*t % q]*w[t].conjugate() for t in U)
        assert abs(total-abs(sum(G[t]*w[t] for t in U))**2) < 1e-9
    print("Two-variable transform, masks, inverse, correlations and centered sum.")


def ratios():
    # Cyclic unit groups with a chosen primitive root.
    for q, root in ((5, 2), (7, 3), (11, 2), (13, 2), (17, 3), (19, 2)):
        n = q-1
        U = [pow(root, i, q) for i in range(n)]
        assert len(set(U)) == n
        p = primitive(q, {u: e(u, q) for u in U})
        G = transform(q, p, 1)
        g = [G[x] for x in U]
        w = [e(x*x+2, q+1)*(x+2)/q for x in U]
        energy = sum(abs(v)**2 for v in w)
        def fourier(v):
            return [sum(a*e(-i*j, n) for i, a in enumerate(v))/n for j in range(n)]
        def corr(v, t):
            return fourier([v[(i+t) % n]*v[i].conjugate() for i in range(n)])
        a, b = [corr(g, t) for t in range(n)], [corr(w, t) for t in range(n)]
        gh = fourier(g)
        total = 0j
        for j in range(n):
            for t in range(n):
                check = sum(gh[i]*gh[(i-j) % n].conjugate()*e(i*t, n)
                            for i in range(n))
                assert abs(check-a[t][j]) < 1e-10
            assert sum(abs(a[t][j])**2 for t in range(n)) <= (q/n)**2+1e-10
            terms = [n*a[t][j]*b[t][-j] for t in range(n)]
            assert abs(sum(terms)) <= q/n*energy+1e-10
            cut = terms[::3]
            assert sum(map(abs, cut)) <= len(cut)**0.5*q/n*energy+1e-10
            total += sum(terms)
        assert abs(total-abs(sum(x*y for x, y in zip(g, w)))**2) < 1e-8
    print("Character ratios, shift corrections and reconstruction checked.")


def budgets():
    maxima = [Q(-1)]*3
    for x, eta, delta, rho, f in product(map(Q, (".205", ".206")),
                                         map(Q, (".3939", ".402")),
                                         map(Q, (".3939", ".402")),
                                         map(Q, ("0", ".000001")),
                                         map(Q, ("0", ".206", ".215"))):
        y, z = x+eta, x+delta+rho
        target = -(x+f)/2-Q(".0066")
        assert -Q(".23") < target
        for c in map(Q, (".0133", ".035", ".19", ".23")):
            for b in (Q(0), c/2, c):
                yy, zz, ff = y+b, z-c, f+b-c
                if ff < 0:
                    continue
                pre = b/2-c
                exps = (pre-(x+ff)/2, pre-zz/2,
                        pre+(3*x-yy-zz)/4-ff/2+max(Q(0), ff-x)/2
                        + max(Q(0), zz-yy-x)/4+Q(7, 64)*max(Q(0), zz-2*x))
                assert all(t < target for t in exps)
                maxima = list(map(max, maxima, (t-target for t in exps)))
        for c in map(Q, ("0", ".0133")):
            n = z+eta-Q(".0133")
            assert y+f < 2*(z-c)
            for b in (Q(0), c/2, c):
                lhs = -b-y-z-f+(n-(z-c)+2*(z-c)+y+f+b-c)/2
                assert lhs == -c-b/2+(n-z-y-f)/2 < target
            assert eta-Q(".0133") >= Q(".3806")
    print("Largest excesses over target:", *(float(z) for z in maxima))


if __name__ == "__main__":
    lifts()
    bands()
    ratios()
    budgets()
