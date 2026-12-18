"""Integer enclosures and finite character checks for ODD_PHASES.md."""
from fractions import Fraction as Q
from cmath import exp, pi
from math import gcd
from test_joint_counts import log_bounds, SCALE


def lower(v):
    # Units of 1/10000 except the left deficit D, in thousandths.
    n = 10000
    left = [0]*70
    for d in range(2, 70):
        # Left exponents P, C.  C = 1/2 - D.
        high_c = 5000-10*(d-1)
        low_c = high_c-10
        mass = 0
        for p in range(1500, 2000):
            high_b = n-p-low_c
            assert 4*p > n-low_c and high_b < low_c
            mass += (SCALE*10*n)//((p+1)*high_c*high_b)
        left[d] = left[d-1]+mass

    mass = cells = pairs = 0
    for a in range(1800, 2350):
        for c in range(4500, 4990):
            low_b = n-(a+1)-(c+1)
            assert a+1 < low_b and low_b+2 < c
            y = v+5000
            cost = (6*max(0, y-5*a)+10*max(0, y-3*low_b)
                    +15*max(0, y-2*c))
            d = min(69, (v-10-cost)//10, (3*a+2*c-15010)//10)
            if d < 2:
                continue
            assert cost+10*d <= v-10 and 3*a+2*c >= 15010+10*d
            # Combine the running left lower bound with this right cell.
            mass += left[d]*n//((a+1)*(c+1)*(low_b+2))
            cells += 1
            pairs += (d-1)*500
    print("v", v/n, "right cells", cells, "four-dimensional cells", pairs,
          "lower", mass, "/", SCALE)
    return Q(mass, SCALE)


def masses():
    main = (Q("0.6838")*Q(log_bounds(Q(17, 12))[1], SCALE)
            *Q(log_bounds(Q(3))[1], SCALE))
    assert main < Q(".26168")
    for v, goal, allowance in [(4600, ".00222", ".00054"),
                                (4650, ".00181", ".00013")]:
        assert lower(v) > Q(goal)
        assert Q(goal)-Q(allowance)-main > -Q(".26")


def delta_test():
    # The divisor switch only needs even weights and w(0)=0.
    # Their finite supports here have no smoothness requirement.
    def w(i):
        return max(0, 6-abs(abs(i)-7))
    def v(i):
        return max(0, 20-abs(i))
    for k in range(-400, 401):
        z = sum(w(j)*v(k//j)-v(j)*w(k//j) for j in range(1, 21) if k % j == 0)
        assert z == (v(0)*sum(w(j) for j in range(1, 21)) if k == 0 else 0)


def phase(x):
    return exp(2j*pi*(x % 1))


def subgroup_tests():
    # Entries indexed by powers of a generator. Check twisted squares,
    # subgroup cancellation and the projection onto each local order.
    eps = 2.e-8
    for p in (5, 7, 13, 17, 31, 41, 97):
        n = p-1
        g = next(i for i in range(2, p) if len({pow(i, j, p) for j in range(n)}) == n)
        elements = [pow(g, j, p) for j in range(n)]
        char = [[phase(i*j/n) for j in range(n)] for i in range(n)]
        div = [h for h in range(1, n+1) if n % h == 0]
        for h in div:
            group = [i*n//h for i in range(h)]
            e = [phase(2*a/p) for a in elements]
            bound = max(abs(sum(phase(v*elements[i]/p) for i in group))
                        for v in range(1, p))
            corr = [sum(e[(u+t) % n]*e[t].conjugate() for t in group)
                    for u in group]
            for j in range(h):
                z = sum(char[j][t]*e[t] for t in group)
                sq = sum(char[j][u]*c for u, c in zip(group, corr))
                assert abs(sq-abs(z)**2) < eps
                assert abs(z)**2 <= h+(h-1)*bound+eps
            # One subgroup projector for each divisor. Test on all exponents.
            for j in range(n):
                y = sum(char[j][t] for t in group)/h
                assert abs(y-int((n//h) % (n//gcd(n, j)) == 0)) < eps

        # A non-diagonal relation, with a nontrivial target twist.
        r, s, ell = 2, -3, 1
        x = [complex((3*i+2) % 7, (i+3) % 4) for i in range(n)]
        y = [complex(i % 5, (i*i+4) % 9) for i in range(n)]
        gauss = [sum(e[t]*char[i][t] for t in range(n))/n for i in range(n)]
        target = sum(e[t]*sum(x[i]*char[i][t] for i in range(n))
                     *sum(y[j]*char[j][t] for j in range(n)).conjugate()
                     for t in range(n))/n
        parts = {d: 0j for d in div}
        for i in range(n):
            for j in range(n):
                order = n//gcd(r*i+s*j-ell, n)
                parts[order] += gauss[(i-j) % n]*x[i]*y[j].conjugate()
        assert abs(sum(parts.values())-target) < eps
        # The shifted Gauss multiplier is unitary even at full conductor.
        assert abs(sum(abs(v)**2 for v in gauss)-1) < eps
    print("Twisted subgroup squares, order masks and full numerator sums verified")

    # Numerical illustration in Section 6. The 48 characters are one
    # nontrivial restriction class on the subgroup of order 21.
    p, h = 1009, 21
    H = [t for t in range(1, p) if pow(t, h, p) == 1]
    assert len(H) == h and (p-1)//h == 48
    signed = max(abs(sum(phase(2*j*t/p) for t in H))/h for j in range(1, p))
    unsigned = (1+47*p**.5)/(p-1)
    assert signed < .449 and unsigned > 1.48
    print("Order-21 subgroup", signed, unsigned)


if __name__ == "__main__":
    masses()
    delta_test()
    subgroup_tests()
