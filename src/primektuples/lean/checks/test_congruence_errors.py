"""Arithmetic checks for CONGRUENCE_ERRORS.md, independent of Lean."""
from cmath import exp as cexp
from fractions import Fraction as Q
from itertools import product
from math import exp, gcd, pi


def phase(a):
    return cexp(2j*pi*float(a % 1))


def cases():
    # Include composite steps sharing factors with the labels or r.
    for p, b, h in ((11, 6, 1), (17, 5, 2), (23, 9, 2), (13, 3, 1)):
        y = p+2*b*h
        assert all(y % j for j in range(2, int(y**.5)+1))
        for d, e in product((1, 3, 5, 7, 9, p, y), repeat=2):
            yield p, y, b, h, d, e


def inverse_classes():
    good = bad = shared = 0
    for p, y, b, h, d, e in cases():
        n, q = y*d, p*e
        compatible = gcd(d, p) == gcd(e, y) == gcd(d, e) == 1
        assert compatible == (gcd(n, q) == 1)
        # One complete quotient period, enumerated from the original equations.
        roots = [m for m in range(b*d*e)
                 if (m*p-2) % (b*d) == (m*y-2) % (b*e) == 0]
        if not compatible:
            assert not roots and all((n*u+4*h) % q for u in range(q))
            bad += 1
            continue
        u = (-4*h*pow(n, -1, q)) % q
        v, m = (n*u+4*h)//q, (b*d*u+2)//p
        assert roots == [m % (b*d*e)]
        assert m*p == b*d*u+2 and m*y == b*e*v+2
        assert e*v-d*u == 2*h*m
        good += 1
        shared += int(gcd(b, d*e) > 1)
    assert min(good, bad, shared) > 0
    print(f"{good} inverse classes, {bad} exclusions, {shared} shared step factors.")


def phases_and_poisson():
    count = 0
    for p, y, b, h, d, e in cases():
        n, q = y*d, p*e
        if gcd(n, q) > 1:
            continue
        for r in (1, 2, 3, 4, 6):
            if gcd(r, n*q) > 1:
                continue
            i, j = pow(r*n, -1, q), pow(q, -1, r)
            # Directly enumerate the local m,U,V classes through each period.
            direct = set()
            predicted = {((b*z+2)*pow(p, -1, r) % r, z,
                          (z+2*h*(b*z+2)*pow(p, -1, r)) % r)
                         for z in range(r)}
            for t in range(r):
                u0 = (-4*h*r*i+t*q*j) % (r*q)
                assert u0 % r == t and (n*u0+4*h) % q == 0
                m0, v0 = (b*d*u0+2)//p, (n*u0+4*h)//q
                direct.add((m0 % r, d*u0 % r, e*v0 % r))
                for k in (-7, -1, 0, 3, 5):
                    assert (Q(k*u0, r*q)-Q(-4*h*k*i, q)-Q(k*t*j, r)) % 1 == 0
                # Gaussian centered at c. Sum the original m progression
                # and the dual frequencies using the two separated phases.
                period = b*d*e*r
                M, c = Q(2*period, 5), Q(3, 4)
                real = sum(exp(-pi*float((m0+l*period)/M-c)**2)
                           for l in range(-10, 11))
                dual = sum(float(M/period)*exp(-pi*float(k*M/period)**2)
                           * phase(-c*k*M/period)
                           * phase(Q(2*k, b*d*r*q))
                           * phase(Q(-4*h*k*i, q))*phase(Q(k*t*j, r))
                           for k in range(-18, 19))
                assert abs(dual-real) < 1e-12
                count += 1
            assert direct == predicted
    assert count > 100
    print(f"{count} small residues, separated phases and Gaussian transforms checked.")


def exponents():
    theta = Q(7, 64)
    terms = [(Q(1, 12), Q(1, 3)),
             ((1-2*theta)/(12-28*theta), (2-7*theta)/(6-14*theta)),
             (Q(3, 28), (2-7*theta)/(14-28*theta)), (Q(1), Q(-1, 2))]
    assert terms[1] == (Q(25, 286), Q(79, 286))
    assert terms[2][1] == Q(79, 700)
    assert 2*Q(".3255") == Q(".651")
    for s, t in terms:
        def corners(interval):
            return product([Q(".205"), Q(".206")],
                           [Q(".203"), Q(".204")], interval, interval)

        def cost(x, y, a, c):
            return x+(a+c)/2+(1-s)*(x+max(a, c))-t*(x+y+a+c-1)

        loss = Q(7, 10**6)
        assert 5+1-s-t <= 7
        main = max(cost(*z) for z in corners([Q(0), Q(".3255")]))
        assert main+loss < Q(".99998")
        low = max(cost(x, y, a, c)+(1-t)*(Q(".063")-(x+y+a+c-1))
                  for x, y, a, c in corners([Q(".3939"), Q(".402")]))
        assert low+loss < Q(".9996")
        full = cost(Q(".206"), Q(".203"), Q(".402"), Q(".402"))
        print(f"({s},{t})  main={float(main):.9f}  low={float(low):.9f}  "
              f"full={float(full):.9f}")
    assert Q(".99998")+Q(8, 10**7) < Q(".99999")
    assert 2*(Q(".202")+Q(".1235")) == Q(".651")
    print("All four trilinear terms, sieve losses and the 0.651 range verified.")


if __name__ == "__main__":
    inverse_classes()
    phases_and_poisson()
    exponents()
