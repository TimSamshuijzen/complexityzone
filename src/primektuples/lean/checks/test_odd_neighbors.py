"""Exact finite checks for ODD_NEIGHBORS.md. No estimates of limits."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import gcd, prod
from test_joint_counts import log_bounds, SCALE


def lower(v):
    assert v >= 1
    if v > 3:
        return lower(Q(2))+lower(v/2)
    return Q(log_bounds(v)[0], SCALE)


def masses():
    l3 = lower(Q(3))
    start = Q(3, 20)
    end = Q(1, 5)
    width = lambda a: a*(1-start)/(start*(1-a))
    right = Q(6836, 10000)
    left = l3*lower(width(end))
    main = left*right
    top = 4*Q(6838, 10000)*Q(log_bounds(width(end))[1], SCALE)
    assert main > Q(".26158") and top < Q(".953")
    assert (main-Q(".26"))/top > Q(".0016")
    print("Gap 2 lower main and upper family", float(main), float(top))
    for a, c, bound in [(".16", ".18", ".00819"), (".152", ".167", ".0000473")]:
        a, c = Q(a), Q(c)
        part = l3*lower(width(a))*lower(6*c)*lower((1-2*c)/c)
        assert part > Q(bound)
        print("Inner rectangle", float(a), float(c), float(part))


def ranges():
    # The bounding lines in u have to hold also at the point where
    # a two-mark option enters. Use integer thousandths for the narrow tests.
    for t, b, c in [(450, 480, 540), (458, 458, 501)]:
        assert 11*t+b+c < 6000
        assert 7*t+max(b, c) < 3725
        for u in range(1, t+1):
            both = []
            for v in (b, c):
                costs = [0, 3*u+3*t-3000+v, u+t-725]
                if 3*u >= 1000:
                    costs.append(Q(t)-Q(1000, 3))
                both.append(max(costs))
            assert sum(both) < u
        print("Narrow inequalities", t, "verified")
    # Full range approaches equality. Failure of the bound on the
    # two unmarked lines is expected immediately beyond the endpoint.
    assert 2*Q(3, 7)+3*Q(3, 7)-2+3*Q(3, 7)-1 == Q(3, 7)
    assert 7*Q(".429")-3 > 0
    for t in (400, 420, 428):
        for u in range(1, t+1):
            one = [0, u+t-725]
            if 3*u >= 1000:
                one.append(Q(t)-Q(1000, 3))
            assert max(one+[2*u+3*t-2000])+max(one+[u+2*t-1000]) < u


def local():
    # Local Euler factors at zero, including coincident shifts mod p.
    for p in (2, 3, 5, 7, 11):
        for shifts in ((0, 2, 4), (0, 6, 12), (0, 10, 14), (3, 7, 13)):
            nu = len(set(h % p for h in shifts))
            for copies in ((2, 2, 2), (2, 4, 2), (4, 4, 4)):
                weight = lambda n: prod((1-int((n+h) % p == 0))**c
                                        for h, c in zip(shifts, copies))
                assert sum(weight(n) for n in range(p)) == p-nu
                for i, h in enumerate(shifts):
                    count = sum(prod((1-int((n+v) % p == 0))**copies[j]
                                     for j, v in enumerate(shifts) if i != j)
                                for n in range(p) if gcd(n+h, p) == 1)
                    assert Q(count, p-1) == Q(p-nu, p)/Q(p-1, p)


def support():
    # Arbitrary nonnegative weights. The deleted gap set is chosen first.
    shifts = range(7)
    sets = [s for s in combinations(shifts, 3)
            if all(j-i != 2 for i, j in combinations(s, 2))]
    for bits in product(range(2), repeat=7):
        total = weight2 = count = reps = surplus = 0
        for x in shifts:
            w = weighted = 0
            for i, s in enumerate(sets):
                a = (x*i+1) % 5
                hits = sum(bits[(x+h) % 7] for h in s)
                surplus += a*(hits-1)
                w += a
                if hits >= 2:
                    weighted += a
                    reps += 1
            total += weighted
            weight2 += w*w
            count += int(weighted > 0)
        assert surplus <= 2*total and total*total <= count*weight2 and count <= reps


def actual(X):
    # Compare factor lists with a construction from unordered prime products.
    spf = list(range(X+1))
    for p in range(2, X+1):
        if spf[p] == p:
            for j in range(p*p, X+1, p):
                spf[j] = min(spf[j], p)
    def factors(n):
        while n > 1:
            yield spf[n]
            n //= spf[n]
    ps = [i for i in range(2, X+1) if i == spf[i]]
    left = set()
    for p in ps:
        if p**5 >= X:
            break
        if p**20 <= X**3:
            continue
        for q in ps:
            if p*q*q >= X:
                break
            if p*q**4 <= X:
                continue
            for r in ps:
                if p*q*r > X:
                    break
                if r > q:
                    left.add(p*q*r)
    right = set()
    for m in range(2, X+1):
        fs = list(factors(m))
        if m*m >= X and len(fs) == len(set(fs)) == 3 and fs[0]**6 > X:
            right.add(m)
    for h in (2, 4, 6, 10):
        total = signed = odd = 0
        for m in right:
            if m <= h:
                continue
            fs = list(factors(m-h))
            if len(fs) < 2 or len(set(fs)) != len(fs):
                continue
            p = fs[0]
            if p**20 <= X**3 or p**5 >= X or p*fs[1]**4 <= X:
                continue
            assert 2 <= len(fs) <= 4
            total += 1
            odd += len(fs) % 2
            signed += (-1)**(len(fs)-1)
        assert 2*odd == total+signed
        assert odd == sum(n+h in right for n in left)
        if h == 2:
            expected = {10000: (5, 12), 100000: (41, 101),
                        115453: (39, 109), 250000: (163, 395)}
            assert (odd, total) == expected[X]
            print("Finite sample only", X, "odd", odd, "total", total)


if __name__ == "__main__":
    masses()
    ranges()
    local()
    support()
    for X in (10000, 100000, 115453, 250000):
        actual(X)
