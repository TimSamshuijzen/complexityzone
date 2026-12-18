"""Outward arithmetic and finite checks for JOINT_COUNTS.md."""
from fractions import Fraction as Q
from math import gcd, prod
from collections import Counter

SCALE = 10**18


def log_bounds(x):
    """Integer multiples of 1/SCALE bracketing log(x), for 1 <= x <= 3."""
    assert 1 <= x <= 3
    a, b = x.numerator - x.denominator, x.numerator + x.denominator
    y = (SCALE*a)//b
    z = (SCALE*a+b-1)//b
    lo = hi = 0
    for j in range(1, 50, 2):
        lo += (2*y)//j
        hi += (2*z+j-1)//j
        y = y*a*a//(b*b)
        z = (z*a*a+b*b-1)//(b*b)
    # First omitted odd power is 51. The geometric ratio is at most 1/4.
    return lo, hi+(8*z+152)//153


def level(t):
    return min((3*t+8)/14, (7-6*t)/10)


def placement():
    # Linear conditions on each piece suffice at its two endpoints.
    for a in (Q(2, 15), Q(3, 19), Q(1, 6)):
        l = level(a)
        u, v = (2-2*l)/3, 2*l-1
        assert Q(3, 5) <= l <= Q(23, 38)
        assert 2*v-u <= a <= u-v/2
        assert 2*a+u <= l < 3*u-a
        assert a < v and 2*a < 1-l and u > v
        assert 3*a < l
    for i in range(40, 51):
        a = Q(i, 300)
        l = level(a)
        u, v = (2-2*l)/3, 2*l-1
        for j in range(i+1):
            b = Q(j, 300)
            for k in range(j+1):
                c = Q(k, 300)
                if a+b+3*c > l:
                    continue
                assert (c <= u-v or v <= a+b <= u or
                        (v <= a+c <= u and a+2*b+c <= l) or
                        (v <= b+c <= u and 2*a+b+c <= l))


def joint_upper(count=32000):
    # U(15/2) is bounded above by a right sum on [0,3/2].
    # (2+x)/(1+x) > log(1+x) throughout this interval.
    total = 0
    for i in range(1, count+1):
        a = Q(3*i, 2*count)
        hi = log_bounds(1+a)[1]
        d = 4*count+3*i
        total += (3*hi+d-1)//d
    upper = Q(10, 3)*(1+Q(total, SCALE))
    # On a cell use the right endpoint for log(level/t-2).
    # At both slopes level(t)-t decreases. Use the left endpoint
    # for that factor and the right endpoint for t.
    lower = 0
    for i in range(count):
        left = Q(2, 15)+Q(i, 30*count)
        right = left+Q(1, 30*count)
        lo = log_bounds(level(right)/right-2)[0]
        lower += int(2*lo/(30*count*right*(level(left)-left)))
    assert upper-Q(lower, SCALE) < Q("3.5412")
    # Independent constant-level check at the sixth root.
    plain = 0
    for i in range(1, count+1):
        hi = log_bounds(1+Q(3*i, 5*count))[1]
        d = 10*count+3*i
        plain += (3*hi+d-1)//d
    assert Q(10, 3)*(1+Q(plain, SCALE)) < Q("3.546")
    print("Joint upper certificate", float(upper-Q(lower, SCALE)))
    return upper-Q(lower, SCALE)


def densities():
    # h_j(v) on a mesh with step 1/n. Bracket integrand numerator
    # and denominator separately, rounding outward on every cell.
    n = 100000
    hi = lo = [SCALE]*(6*n+1)
    upper = {}
    for k in range(2, 6):
        l = [0]*len(lo)
        h = l.copy()
        for i in range(k*n, 6*n):
            j = i-n
            l[i+1] = l[i]+lo[j]//(j+1)
            h[i+1] = h[i]+(hi[j+1]+j-1)//j
        lo, hi = l, h
        for s in (Q("4.92"), Q("5.5"), Q(6)):
            upper[s, k] = Q(hi[int(s*n)], SCALE)
        if k == 2:
            assert Q(lo[-1], SCALE) > Q("1.6094")
        if k == 3:
            assert Q(lo[-1], SCALE) > Q(".6836")
    rows = [
        ("4.92", "2.14246", ".012100", ".384180", "0", ".8215"),
        ("5.5", "2.69441", ".039328", ".544633", ".25", "1.2017"),
        ("6", "3.11585", ".075644", ".683699", ".5", "1.7242"),
        ("6", "3.11585", ".075644", ".683699", "1", "2.8637"),
    ]
    for row in rows:
        s, bound, g, h, t, target = map(Q, row)
        a = Q(7, 2)*log_bounds(Q(3))[0]-4*log_bounds(6/(s-1))[1]
        assert a/SCALE > bound
        assert upper[s, 4]+upper[s, 5] < g
        assert upper[s, 3] < h
        assert bound-Q(10, 3)*(g+(1-t)*h) > target


def prime_factors(x):
    f = [[] for _ in range(x+1)]
    for p in range(2, x+1):
        if not f[p]:
            for n in range(p, x+1, p):
                f[n].append(p)
                m = n//p
                while m % p == 0:
                    f[n].append(p)
                    m //= p
    return f


def partitions():
    f = prime_factors(50000)
    starts = [m for m in range(10, len(f)) if f[m-2] == [m-2]]
    for u, v in ((2, 3), (3, 7), (7, 23), (23, 31)):
        rough = [m for m in starts if min(f[m]) > u]
        survivors = [m for m in rough if min(f[m]) > v]
        losses = Counter(min(f[m]) for m in rough if min(f[m]) <= v)
        assert len(rough) == len(survivors)+sum(losses.values())
        for p, count in losses.items():
            assert count == sum(m % p == 0 and min(f[m]) >= p for m in starts)
        for t in (Q(0), Q(1, 4), Q(1, 2), Q(1)):
            a = Counter(len(f[m]) for m in rough)
            b = Counter(len(f[m]) for m in survivors)
            assert (b[1]+a[2]+t*a[3] >= len(survivors)
                    - sum(j for k, j in b.items() if k >= 4)-(1-t)*b[3])
    for d in range(1, 100):
        for k in range(1, 200):
            assert (-1)**len(f[d*k]) == (-1)**len(f[d])*(-1)**len(f[k])
    for d in range(1, 60, 2):
        ps = [2, 3, 5, 7, 11]
        q = prod(ps)
        num = sum(gcd(d*k-2, q) == 1 for k in range(q))
        assert Q(num, q) == prod(1-Q(1, p) for p in ps if d % p)
    assert Q("1.6094")*Q(7, 4)+Q(".6836")/4 > Q("2.987")


def composite_tail():
    # Test the truncated von Mangoldt identity for every start using
    # integer exponent vectors in place of floating point logarithms.
    x = 50000
    f = prime_factors(x)
    divisors = [[] for _ in range(x+1)]
    for d in range(1, x+1):
        for n in range(d, x+1, d):
            divisors[n].append(d)
    events = set()
    for m in range(2, x+1):
        if (m*m < x or len(f[m]) not in (2, 3) or
                len(set(f[m])) != len(f[m]) or f[m][0]**6 <= x):
            continue
        n = m-2
        expected = Counter()
        if len(set(f[n])) == 1:
            expected[f[n][0]] = 1
        for limit in (31, 98, 167):
            small, large = Counter(), Counter()
            for d in divisors[n]:
                if len(f[d]) != len(set(f[d])):
                    continue
                e = n//d
                if d > limit and e == 1:
                    continue
                if d > limit:
                    assert d*e+2 == m and e > 1 and len(f[n]) > 1
                    events.add(len(f[m]))
                part = small if d <= limit else large
                for p in f[e]:
                    part[p] += (-1)**len(f[d])
            small.update(large)
            assert all(small[p] == expected[p] for p in set(f[n]))
    assert events == {2, 3}


if __name__ == "__main__":
    placement()
    joint_upper()
    densities()
    partitions()
    composite_tail()
    print("Joint counts passed")
