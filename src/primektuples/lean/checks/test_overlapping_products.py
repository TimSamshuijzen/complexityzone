"""Arithmetic checks for OVERLAPPING_PRODUCTS.md. Run with Python 3."""
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement
from math import factorial
from random import Random

from test_joint_counts import log_bounds, SCALE
from test_active_pairs import charge, ramp, score
from test_adaptive_budget import H, HIGH, fits, upper_exp


def subs(a):
    for j in range(len(a)+1):
        yield from combinations(a, j)


def diff(a, b, t):
    return ramp(t)-ramp(a+t)-ramp(b+t)+ramp(a+b+t)


def cost(t):
    # Units of 1/12000. The four corners use a,b as local minima.
    a, b, *rest = t
    if not rest:
        return 2*charge(a, b)+(3*a if a <= 200 < b else 0)
    if len(rest) == 1:
        return 0
    return 12*max(0, (-1)**(len(rest)+1)*diff(a, b, sum(rest)))


def check_list(A):
    a, b, *tail = A
    signed = sum((-1)**(len(s)+1)*diff(a, b, sum(s)) for s in subs(tail))
    assert signed == score(A)
    paid = 0
    for s in subs(A):
        if len(s) < 2:
            continue
        p = cost(s)
        assert 0 <= p <= 12000
        assert not p or 200 < sum(s) < (Q(1340, 3) if len(s) == 2 else 400)
        paid += p
    assert 12*signed <= paid


def sign_checks():
    for a in range(5, 241):
        for b in range(a, 241):
            p = cost((a, b))
            assert 0 <= p <= 12000
            assert not p or 200 < a+b < Q(1340, 3)
    # Include the single small factor at full size.
    pts = (201, 210, 218, 223, 224, 225, 233, 239, 240)
    for t in combinations_with_replacement(pts, 4):
        check_list([1000-sum(t), *t])
    witness = [108, 223, 223, 223, 223]
    assert sum(witness) == 1000
    total = sum(cost(t) for t in combinations(witness, 2))
    assert total-4*witness[0] < 12*score(witness) < total
    rng = Random(23)
    for _ in range(1200):
        k = rng.randrange(2, 11)
        a = sorted(rng.randint(5, 240) for _ in range(k))
        if sum(a) <= 760 or 999 <= sum(a) <= 1000:
            check_list(a)
    for k in range(4, 13):
        for a in range(5, 761//k, 9):
            check_list([a]*k)


def repeated():
    # Units of 10^-7, including the rounding on marked factors.
    assert 4425502+2*H == 4516000
    assert 4441000+75000 == 4516000
    assert 4441000-4425502-1 > 15400
    assert 4425502-2*1780000-430000 > 430000
    assert 4425502-2*1780000-2*285000 > 285000
    assert 4441000-1300000-1650000-75000 < 1420000
    for a in (1300000, 1780000):
        for b in (1650000, 1780000):
            assert fits((b, a, 4441000+5*75000-a-b), 19, HIGH)
            assert b+10000 <= 1800000
    # In a common family the number of ordered distinct choices is (y)_j.
    for y in range(221):
        p = [1]
        for j in range(1, 6):
            p.append(p[-1]*(y-j+1))
        upper = p[2]-Q(p[3], 2)+Q(p[4], 6)
        assert upper-Q(p[5], 24) <= y*(y >= 2) <= upper
        assert y*(y >= 5) <= Q(p[5], 24)

    def loglo(x):
        return Q(log_bounds(x)[0], SCALE)

    def loghi(x):
        return Q(log_bounds(x)[1], SCALE)

    mu = Q(75*221, 10000)
    lo, hi = Q(".50531"), Q(".50532")
    assert lo < loglo(mu) <= loghi(mu) < hi
    eps = Q(8, 10**11)
    l = [lo**j*(1-eps) for j in range(6)]
    u = [hi**j*(1+eps) for j in range(6)]
    lower = l[2]-u[3]/2+l[4]/6-u[5]/24
    upper = u[2]-l[3]/2+u[4]/6
    assert Q(".50530") < l[1] < u[1] < Q(".50533")
    assert Q(".200315") < lower <= upper < Q(".20171")
    assert u[5]/24 < Q(".001374")
    assert Q(".3964")*Q(".50533") < Q(".200315")
    assert Q(".3992")*Q(".50530") > Q(".20171")
    assert Q(".0069")*Q(".200315") > Q(".001374")

    assert loglo(Q(165, 130)) > Q(".238")
    assert loglo(Q(178, 165)) > Q(".075")
    nu = Q(".125")+27*Q(".02")*Q(".19")
    mark = Q(221, 2)*nu*Q(".644")*(Q(".238")*Q(".075")+Q(".075")**2/2)
    assert mark > Q(".3346")
    assert 5*loghi(Q(2))+loghi(Q(1566*221, 10000*32)) < Q("3.55")
    assert Q(".4516")-Q(".295") == Q(".1566")
    assert Q(".4516")-Q(45249, 10**7)-Q(".356")-4*Q(1, 10**7) > Q(".091")
    # s(R) = sum of the r exponents, integrating the indicated slot last.
    psi = Q(".004525")/Q(".091")*(Q("3.55")**2/2+Q("3.55")**3/6)
    assert psi < Q(".685")
    assert loglo(Q(2))*2+loglo(Q(430, 300)) > Q("1.74")
    assert loglo(Q(2))+loglo(Q(285, 150)) > Q("1.33")
    core = Q(".3346")/Q(".685")*Q(".00154")/Q(".142")*(Q("1.74")+Q("1.33")**2/2)
    assert core*Q(".200315") > Q(".00278")
    print("Repeated share", float(lower/u[1]), float(upper/l[1]))
    print("Repeated mass above", float(core*Q(".200315")))


def isolation():
    # A toy set of two types. All reserved slots are private to a type.
    types = [({1, 2}, (10, 11, 12)), ({2, 3}, (13, 14, 15))]
    reserved = set(range(10, 16))
    bins = {i: (i if i < 10 else 1) for i in range(1, 16)}
    bins[4] = 2
    labels = []
    for template, slots in types:
        for mark in combinations(bins, 2):
            if {bins[t] for t in mark} == template and not set(mark).intersection(slots):
                labels.append((set(mark), set(slots)))
    cases = [0]*3
    for T, R in labels:
        B = {bins[t] for t in T}
        for V, W in labels:
            if (T, R) == (V, W):
                continue
            if T & reserved:
                cases[0] += 1
            elif W-(T | R):
                cases[1] += 1
            else:
                assert any(bins[v] in B for v in V-(T | R))
                cases[2] += 1
    assert min(cases) > 0
    assert upper_exp(Q(4)) < 55
    assert 4*2000*Q("1.000001")*221*55*6 < 10**10
    assert 4*221*2**221 < 10**71
    assert 221*Q("2.2932")*55 < 28000
    err = 21*Q(1, 10**7)+28000*Q(8, 10**11)
    assert err == Q(".00000434") and Q("2.2")*err < Q(".0000096")
    assert Q(".570494")+err+Q(".000001") < Q(".5705")
    assert Q("1.21851")+err+Q(".000001")+Q(1, 10**29) < Q("1.218516")
    assert 4*Q(1, factorial(43)) < Q(1, 10**50)
    assert 2*Q("1.6094")-Q("2.2932")-Q(".000002") > Q(".92559")


def short_lists():
    n = 60000
    low = high = [SCALE]*(20*n//3+1)
    masses = []
    for k in range(2, 7):
        l = [0]*len(low)
        h = l.copy()
        for i in range(k*n, len(low)-1):
            j = i-n
            l[i+1] = l[i]+low[j]//(j+1)
            h[i+1] = h[i]+(high[j+1]+j-1)//j
        low, high = l, h
        masses.append((Q(l[-1], SCALE), Q(h[-1], SCALE)))
    print("List masses", [(float(a), float(b)) for a, b in masses])
    triple = Q(".6838")
    assert Q("3.825")*triple+Q("3.546")*masses[1][1] < Q("5.69")
    prod = Q("2.29311")*sum(a for a, _ in masses[:2])
    assert prod > Q("5.9654")
    assert sum(b for _, b in masses[2:]) < Q(".14159")
    assert Q(log_bounds(Q(5, 2))[0]+log_bounds(Q(2))[0], SCALE) > Q("1.6094")

    def lo(a, b):
        return Q(log_bounds(Q(a, b))[0], SCALE)

    l0 = 4*lo(17, 7)-Q(256, 7*16*3*56)
    l1 = Q(10, 3)*lo(3, 1)
    l2 = 4*lo(7, 3)
    lower = l0*(Q("2.29311")-Q(log_bounds(Q(2))[1], SCALE))
    lower += l1*lo(4, 3)+l2*lo(3, 2)-Q("3.51162")-4*Q(".14159")
    assert lower > Q("4.0065")
    print("Product and lower bound", float(prod), float(lower))

    # Upper estimate at t = 20/3. Integrate the upper sieve function.
    # (2+x)/(1+x) > log(1+x) throughout the mesh.
    mesh = 12000
    sums = [0]
    for i in range(1, mesh*7//6+1):
        lu = log_bounds(1+Q(i, mesh))[1]
        assert lu*(mesh+i) < (2*mesh+i)*SCALE
        sums.append(sums[-1]+(lu+2*mesh+i-1)//(2*mesh+i))

    def F(v):
        x = (Q(20, 3)*v-3)*mesh
        j = -(-x.numerator//x.denominator)
        return 2*(1+Q(sums[j], SCALE))/v

    main = Q("2.2932")-Q(log_bounds(Q(2))[0], SCALE)
    N = 12000
    extra = Q()
    for i in range(N//3, N//2):
        v = min((2+3*Q(i, N))/5, 1-Q(i+1, N))
        # Round before adding so the denominator stays bounded.
        a = F(v)*N/(i*(N-i))
        extra += Q(-(-a.numerator*SCALE//a.denominator), SCALE)
    print("Uniform", float(F(Q(3, 5))), "Remainder", float(extra))
    print("Before the two subtractions", float(main*F(Q(3, 5))+extra))
    assert F(Q(3, 5)) < Q("3.824102")
    assert main < Q("1.600053") and extra < Q("2.688595")
    upper = Q("1.600053")*(Q("3.824102")-Q(".00615")-Q(".00551"))+Q("2.688595")
    assert upper < Q("8.7888")
    assert Q("8.7888")-Q("2.29311")-Q("5.9252") < Q(".5705")
    assert upper-Q("2.29311")-Q("5.9252") < Q(".5705")
    print("Short-list target", float(upper-Q("2.86361")))


def third_gain(n=3600, parts=4):
    # Units for a,b,c are 1/n. Levels are in units of 1/(280*n).
    # D(x) = 1+1/x-log x decreases from 2 to above 0.23 on [1,3].
    grid = 4000
    table = [SCALE+grid*SCALE//i-log_bounds(Q(i, grid))[1]
             for i in range(grid, 3*grid+1)]
    assert 100*min(table) > 23*SCALE
    assert n % 120 == 0
    total = used = 0

    def theta(i):
        return min(140*(n+i), 140*(2*n-3*(i+2)))

    for i in range(n//10, n//6):
        if i == 3*n//20:
            assert Q(total, SCALE) > Q(".00551")
        outer = max(168*n, min(20*(8*n+3*(i+1)), 28*(7*n-6*i)))
        for j in range((5*n//8-i+5)//6, i):
            t = i+j
            pair = min(140*(n+t+2), 140*(2*n-3*t))
            third = min(20*(8*n+3*(i+1)), 35*(5*n+3*(j+1-i)))
            base = max(outer, pair, third)
            for k in range((5*n//8-t+4)//5, min(j, (5*n//8-t)//3)):
                hi = max(theta(i+k), theta(j+k))
                lo = max(base, 280*(t+3*k+5))
                if hi <= lo:
                    continue
                used += 1
                left = lo-280*(t+k)
                step = hi-lo
                left *= parts
                num = 560*n*parts*step
                div = (i+1)*(j+1)*(k+1)
                unit = 280*k*parts
                for _ in range(parts):
                    right = left+step
                    idx = (grid*right+unit-1)//unit-2*grid
                    assert 0 <= idx <= 2*grid
                    total += num*table[idx]//(left*right*div)
                    left = right
    bound = Q(total, SCALE)
    print("Third subtraction", n, used, float(bound))
    return bound


if __name__ == "__main__":
    sign_checks()
    repeated()
    isolation()
    short_lists()
    assert third_gain() > Q(".01524")
    assert Q("3.52686")-Q(".01524") == Q("3.51162")
    assert Q("3.51162")-Q("2.29311") == Q("1.21851")
    print("Overlapping product checks passed.")
