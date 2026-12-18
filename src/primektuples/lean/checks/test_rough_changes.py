"""Finite checks for ROUGH_CHANGES.md, using rational or integer bounds."""
from fractions import Fraction as Q
from math import gcd, isqrt, prod


def log_lower(x):
    t = (x - 1) / (x + 1)
    assert 0 < t < 1
    return 2 * sum(t**i / i for i in range(1, 40, 2))


def upper_integrand(b):
    assert 0 < b <= Q(3, 7)
    return sum((-1)**(i-1) * b**i / i for i in range(1, 8)) / (2 + b)


def integral_bounds():
    # Bound h_k(i/N) in units of 10^-18. For the first recurrence
    # only h_1(v) with v >= 1 is used.
    n, scale = 2**15, 10**18
    lo = hi = [scale] * (6*n + 1)
    bounds = {}
    for k in range(2, 6):
        left = [0] * len(lo)
        right = left.copy()
        for i in range(k*n, 6*n):
            j = i - n
            left[i+1] = left[i] + lo[j] // (j+1)
            right[i+1] = right[i] + (hi[j+1] + j-1) // j
        lo, hi = left, right
        for s in (5, 6):
            assert 0 <= lo[s*n] <= hi[s*n]
            bounds[k, s] = Q(hi[s*n], scale)
        if k == 2:
            low = high = 0
            for i in range(2*n, 5*n//2):
                low += lo[i] * 5*n // ((i+1)*(5*n-i))
                d = i*(5*n-i-1)
                high += (hi[i+1] * 5*n + d-1) // d
            jlo, jhi = Q(low, scale), Q(high, scale)
    assert Q("0.087170") < jlo <= jhi < Q("0.087185")
    for s, limits in [(6, (1609451, 683699, 74769, 875)),
                      (5, (1386306, 406105, 14889))]:
        for k, limit in enumerate(limits, 2):
            assert bounds[k, s] < Q(limit, 10**6), (s, k, bounds[k, s])
    assert bounds[5, 5] == 0
    a6, a5 = (Q(7, 2)*log_lower(Q(4*s, 7)-1) for s in (6, 5))
    assert a6 > Q("3.10555") and a5 > Q("2.16663")
    step = Q(3, 7000)
    upper = Q(7, 2)*(1+step*sum(upper_integrand(i*step) for i in range(1, 1001)))
    assert upper < Q("3.625")
    assert a6 - 4*(bounds[4, 6]+bounds[5, 6]) > Q("2.8029")
    assert a5 - 4*(bounds[4, 5]+jhi) > Q("1.7583")
    assert bounds[2, 6]+bounds[3, 6] < Q("2.2932")
    assert bounds[2, 5]+bounds[3, 5]-jlo < Q("1.7053")


def local_factors():
    for gap in (2, 4, 6, 10, 30):
        local_factors_at_gap(gap)


def local_factors_at_gap(gap):
    primes = (2, 3, 5, 7, 11)
    for t in (2, 4, 7, 8, 11):
        a = 30*t
        for fourth in (False, True):
            offsets = [-gap, a] + ([a-gap] if fourth else [])
            modulus = prod(primes)
            cases = [m for m in range(modulus) if gcd(m, modulus) == 1]
            hits = sum(all(gcd(m+h, modulus) == 1 for h in offsets)
                       for m in cases)
            model = Q(1)
            for p in primes:
                count = len({(-h) % p for h in offsets} - {0})
                density = 1 - Q(count, p-1)
                model *= density
                if p <= 5:
                    wp = Q(p, p-1)
                    sp = (1 - Q(len({0, gap % p}), p))*wp**2
                    assert density*wp**2 == wp*sp
            assert model == Q(hits, len(cases))


def factors_table(n):
    smallest = list(range(n+1))
    for p in range(2, isqrt(n)+1):
        if smallest[p] == p:
            for j in range(p*p, n+1, p):
                if smallest[j] == j:
                    smallest[j] = p
    return smallest


def crossings():
    x, w, y = 100000, 6, 5
    sp = factors_table(x+4*w)
    seen = set()
    for m in range(isqrt(x)+1, x+1):
        if sp[m-2] != m-2:
            continue
        r, factors = m, []
        while r > 1:
            factors.append(sp[r])
            r //= sp[r]
        for s in (5, 6):
            if sp[m]**s <= x or len(factors) != len(set(factors)):
                continue
            assert len(factors) < s
            large = s == 5 and len(factors) == 3 and factors[-1]**2 > x
            marked = len(factors) in (2, 3) and not large
            assert sum([sp[m] == m, marked, large, len(factors) >= 4]) == 1
            if not marked:
                continue
            for t in range(1, 5):
                a = w*t
                q = sp[m+a-2]
                if sp[m+a] != m+a or q > y:
                    continue
                assert w % q and 2*a*(a-2) % q
                assert gcd(m, (m-2)*(m+a)) == 1
                if sp[m] > a+2:
                    assert gcd(m, m+a-2) == 1
                assert sp[m] < m and sp[m+a-2] < m+a-2
                seen.add((s, len(factors)))
                # Two ordinary differences of prime indicators and
                # arbitrary signed centering values at the same start.
                p1, p2 = m-2, m+a
                u, v = m % 13-6, m % 17-8
                assert -((p1-u)*(-p2-v))-p1*p2 == p1*v-u*p2-u*v
    assert seen == {(s, k) for s in (5, 6) for k in (2, 3)}
    # Exact scaling with constant log weight and the v = 1 local term.
    ell, series, rho, mass = 12, Q(13, 10), Q(3, 2), 47
    part = -Q(mass*ell**2, 2*x)
    assert -2*ell*part/(series*rho) == mass*ell**3/(series*rho*x)
    assert mass*ell**2*rho/(series*rho*x) == mass*ell**2/(series*x)


def variance():
    w, t, length = 30, 13, 30*17
    rho = Q(w, sum(gcd(a, w) == 1 for a in range(w)))
    # A periodic sample makes the boundary translation in (17) exact.
    x = [11 if gcd(a, w) == 1 and a % 7 in (1, 2, 4) else 0
         for a in range(length)]
    units = [m for m in range(length) if gcd(m, w) == 1]
    obs = {m: sum(x[(m+w*i) % length] for i in range(1, t+1)) / (rho*t)
           for m in units}
    v = sum((u-1)**2 for u in obs.values()) / length

    def pair(d):
        return Q(sum(x[i]*x[(i+w*d) % length] for i in range(length)), length)

    triangular = Q(2, t*t)*sum((t-d)*pair(d) for d in range(1, t))
    assert rho**2*v == triangular + pair(0)/t - 2*rho*Q(sum(x), length) + rho
    for marks in ([], units, [m for m in units if m % 13 < 4]):
        total = sum(obs[m] for m in marks)
        for r in (Q(18, 100), Q(1), Q(7, 8)):
            assert (2*r-r*r)*len(marks) <= 2*r*total + length*v
        assert (total-len(marks))**2 <= len(marks)*length*v
    r = Q("0.18")
    assert (2*r-r*r)*Q("2.8029") - 2*r*Q("2.2932") > Q("0.09267")
    for t in (2, 11, 40, 101):
        for b in range(1, t+1):
            mass = Q(2, t*t)*sum(t-d for d in range(b, t, b))
            assert 0 <= Q(1, b)-mass <= Q(1, t)
    for p in (7, 11, 13, 17, 19):
        base = 1 - Q(1, (p-1)**2)
        assert base*(1 + Q(1, p*(p-2))) == 1
        for d in range(1, 2*p+1):
            actual = (1-Q(len({0, w*d % p}), p))*Q(p, p-1)**2
            assert actual == base*(1 + Q(int(d % p == 0), p-2))


def averaged_marks():
    length, w, t = 210, 6, 12
    x = [9 if gcd(i, w) == 1 and i % 11 in (3, 5, 6) else 0
         for i in range(length)]
    marks = [int(gcd(i*(i-2), w) == 1 and i % 13 > 2)
             for i in range(length)]

    def corr(d):
        return Q(sum(marks[i]*x[(i+w*d) % length] for i in range(length)), length)

    for size in (1, 2, 5, t):
        smooth = [Q(sum(marks[(i-w*h) % length] for h in range(size)), size)
                  for i in range(length)]
        u = [Q(sum(x[(i+w*d) % length] for d in range(1, t+1)), t)
             for i in range(length)]
        shifted = sum(a*b for a, b in zip(smooth, u))/length
        assert shifted == sum(corr(d+h) for d in range(1, t+1)
                              for h in range(size))/(t*size)
        original = sum(corr(d) for d in range(1, t+1))/t
        assert abs(shifted-original) <= Q(size, t)*max(corr(d) for d in range(1, 2*t+1))
        assert sum(smooth) == sum(marks)
        off = sum((size-d)*sum(marks[i]*marks[(i+w*d) % length] for i in range(length))
                  for d in range(1, size))
        assert sum(a*a for a in smooth) == Q(size*sum(marks)+2*off, size**2)
        assert (shifted*length-sum(marks))**2 <= (
            sum(a*a for a in smooth)*sum((u[i]-1)**2 for i in range(length)
                                         if gcd(i, w) == 1))


def selberg_weights():
    primes = (2, 3, 5, 7, 11)
    for offsets in ((0, -2, 6), (0, -2, 6, 4), (0, -2, 30, 28)):
        nu = {p: len({a % p for a in offsets}) for p in primes}
        divisors = {1: ()}
        for p in primes:
            divisors.update({p*d: fs+(p,) for d, fs in divisors.items()})
        g = {d: prod((Q(nu[p], p) for p in fs), start=Q(1))
             for d, fs in divisors.items()}
        h = {d: prod((g[p]/(1-g[p]) for p in fs), start=Q(1))
             for d, fs in divisors.items()}
        assert sum(h.values())*prod(1-g[p] for p in primes) == 1
        for limit in (4, 17, 100):
            den = sum(h[d] for d in h if d <= limit)
            weights = {}
            for d, fs in divisors.items():
                if d <= limit:
                    tail = sum(h[r] for r in h if r*d <= limit and gcd(r, d) == 1)
                    weights[d] = (-1)**len(fs)*h[d]*tail/(g[d]*den)
            assert weights[1] == 1
            main = sum(a*b*g[d*e//gcd(d, e)]
                       for d, a in weights.items() for e, b in weights.items())
            assert main*den == 1
            for p in primes:
                assert sum(h[d] for d in h if d % p == 0) == g[p]*sum(h.values())


if __name__ == "__main__":
    integral_bounds()
    local_factors()
    crossings()
    variance()
    averaged_marks()
    selberg_weights()
    print("Rough changes passed")
