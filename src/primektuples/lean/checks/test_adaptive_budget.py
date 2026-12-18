"""Outward arithmetic and finite checks for ADAPTIVE_BUDGET.md."""
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, product
from math import comb, factorial
from test_joint_counts import log_bounds, SCALE
from test_active_pairs import charge, score


def derivative_grid(n):
    # Lower sums for the increasing integrand and upper endpoint logarithms.
    values = []
    integral = 0
    for i in range(2*n+1):
        lo, hi = log_bounds(Q(n+i, n))
        values.append(SCALE+integral-((3*n+i)*hi+2*n+i-1)//(2*n+i))
        integral += lo//(2*n+i)
    assert log_bounds(Q(3))[1]*3 < 4*SCALE
    assert min(values) > 0
    return values


def gain(n=30000, parts=8):
    # D is a lower bound for -s^2 times the derivative of F(s)/(2e^gamma).
    g = 4000
    D = derivative_grid(g)
    assert n % 120 == 0
    den = 280*n
    total = 0
    for i in range(n//10, n//6):
        if i == 2*n//15:
            extra = total
        old = max(168*n, min(20*(8*n+3*(i+1)), 28*(7*n-6*i)))
        for j in range((5*n//8-i+5)//6, i):
            pair = min(140*(n+i+j), 140*(2*n-3*(i+j+2)))
            triple = min(20*(8*n+3*i), 35*(5*n+3*(j-i-1)))
            new = max(pair, triple)
            if new <= old:
                continue
            # Use d = level - a - b. At the lower corner d is largest
            # and d/b is largest. Both choices lower the integrand.
            left = parts*(old-280*(i+j))
            step = new-old
            unit = 280*parts*j
            weight = 2*den*parts*step
            if left+parts*step <= 3*unit:
                total += weight*parts*SCALE//((i+1)*(j+1)*left*(left+parts*step))
                continue
            for _ in range(parts):
                right = left+step
                idx = max(0, ((right-3*unit)*g+unit-1)//unit)
                total += weight*D[idx]//((i+1)*(j+1)*left*right)
                left = right
    bound = Q(total, SCALE)
    print("New outer interval", float(Q(extra, SCALE)))
    print("Original outer interval", float(Q(total-extra, SCALE)))
    assert Q(extra, SCALE) > Q(".00615")
    assert Q(total-extra, SCALE) > Q(".00809")
    print("Buchstab subtraction from the original integral", float(bound))
    return bound


def reserve_errors():
    # Bound rho(i/N) from above using the left sum in Dickman's equation.
    n, scale = 10000, 10**30
    a = [scale]*(n+1)
    window = n*scale
    for i in range(n+1, 474*221-n+1):
        a.append((window+i-1)//i)
        window += a[-1]-a[-n-1]
    eps = [Q(1, 10**7), Q(8, 10**11)]
    for level, e in zip((383, 474), eps):
        i = level*221
        assert Q(4*n*a[i-n], i*scale) < e
        assert (1+Q(11, 10)*e)*(1-e) > 1
        assert e+Q(11, 10)*e*(1+e) < Q(22, 10)*e

    # Integrate the antichain bound on every possible mark size.
    intensity = Q("2.2932")*221
    assert log_bounds(Q(240, 197))[1] < SCALE//5
    assert intensity*Q(1, 5)**2 < 21
    assert 5*log_bounds(Q(2))[1]+log_bounds(Q(221*6, 25*32))[1] < 4*SCALE
    s = sum(comb(j-1, (j-1)//2)*Q(4**j, factorial(j)) for j in range(2, 221))
    assert s < 442 and 442*intensity < 226000
    assert Q(22, 10)*(21*eps[0]+226000*eps[1]) < Q(".000045")


def upper_exp(x):
    # Positive x less than 50. The tail has ratios at most x/102.
    return (sum(x**k/factorial(k) for k in range(101))
            + x**101/factorial(101)/(1-x/102))


def absolute_tail():
    # With v = 221*t, integrate exp(-20*v/221)/v on [1,54].
    n = 200
    upper = 0
    for i in range(n, 54*n):
        x = Q(20*i, 221*n)
        poly = sum(x**j/factorial(j) for j in range(6))
        upper += -(-SCALE//(i*poly))
    assert upper < 2*SCALE
    assert upper_exp(Q(20)) < 5*10**8
    # Inactive slots are all in (0.24,1].
    assert log_bounds(Q(2))[1]+log_bounds(Q(25, 12))[1] < 3*SCALE//2
    assert sum(Q(25, 6)*Q(3, 2)**(i-1)/factorial(i) for i in range(1, 5)) < 12
    assert 18*26*3+34*2 < 2000
    v = 45
    assert Q((12+2*(v+1))*6, (12+2*v)*(v+1)) < Q(1, 6)
    series = Q((12+2*v)*6**v, factorial(v))*Q(6, 5)
    # One base term, at most 2000 profiles for the subtractions, and
    # at most 2000 more for the repayments with their tiny inflation.
    cost = 4*5*10**8*(1+2000+2000*Q("1.000001"))*series
    print("Absolute large-count budget", float(cost))
    assert cost < Q(".000001")
    assert 4*5*10**8*(1+2000*Q("1.000001"))*series < Q(".0000005")
    assert Q(".5704985")+Q(".0000005")+Q(".000001") == Q(".5705")


def fee6(x, y):
    # Six times the new charge, with integer thousandths as in test_active_pairs.
    return charge(x, y)+(x if x <= 200 < y else 0)


def quartets():
    pts = sorted(set(range(5, 241, 10)) | {80, 95, 199, 200, 201, 223, 240})
    for A in combinations_with_replacement(pts, 4):
        if 447 <= sum(A) <= 760:
            assert 6*score(A) <= sum(fee6(x, y) for x, y in combinations(A, 2))
    A = [80, 223, 223, 223]
    assert 6*score(A)-sum(fee6(x, y) for x, y in combinations(A, 2)) == -60
    for x in range(5, 241):
        for y in range(x, 241):
            c = fee6(x, y)
            assert 0 <= c <= 6000
            assert not c or 200 < x+y < Q(1340, 3)


# Units of 10^-7 for the rounded exponents.
H = 45249
LOW = 383000
HIGH = 474000
DIRECT = 4990000
MAX = 2400000


def fits(groups, bin_id, reserve):
    x, y, v = groups
    if bin_id is None:
        return x+y+v+reserve <= DIRECT
    lo = bin_id*100000
    hi = lo+100000
    return (x+10000 <= lo and 2*hi+y+2*(v+reserve) <= 9990000
            and 2*hi+5*y+2*(v+reserve) <= 19990000)


def extra_slots(A, profile, reserve):
    # Independent exhaustive maximization in the three groups. Determine
    # the last two capacities by scanning group 2 and filling group 3.
    d = (DIRECT-sum(A)-reserve)//H
    best = (d, 0, 0) if d >= 0 else None
    for bins in product(range(3), repeat=len(A)):
        x, y, v = [sum(a for a, slot in zip(A, bins) if slot == i) for i in range(3)]
        for idx in profile:
            if not fits((x, y, v), idx, reserve):
                continue
            i = (idx*100000-10000-x)//H
            hi = (idx+1)*100000
            for j in range(90):
                bound = min(9990000-2*hi-y-j*H, 19990000-2*hi-5*(y+j*H))
                k = (bound//2-v-reserve)//H
                if k < 0:
                    break
                assert fits((x+i*H, y+j*H, v+k*H), idx, reserve)
                if best is None or sum(best) < i+j+k:
                    best = (i, j, k)
    return best


def merge(groups, minimum):
    slots = []
    for k in groups:
        while k:
            j = min(k, MAX//H)
            slots.append(j*H)
            k -= j
    while len(slots) < minimum:
        v = max(slots)
        assert v >= 2*H
        slots.remove(v)
        slots.extend([v-H, H])
    return slots


def disjoint_transfer():
    # The columns of the direct and adaptive repayments are disjoint.
    common = 4200000+2*(4516000+H+HIGH)
    assert 1780000+10000 <= 1800000
    assert common-1100000-2*1600000 < 9990000
    assert common+3*1780000-2*1600000 < 19990000
    for value, lower in [(Q(16, 11), 374), (Q(178, 160), 106)]:
        lo, hi = log_bounds(value)
        assert lower*SCALE < 1000*lo <= 1000*hi < (lower+1)*SCALE
    assert Q(".03")/(Q(".21")*Q(".79")) > Q(".18")
    nu = Q(".18")+27*Q(".03")*Q(".18")
    lower = Q(221, 2)*nu*Q(".644")*(Q(".374")*Q(".106")+Q(".106")**2/2)
    upper = 221*Q("2.2932")*(Q(".375")*Q(".107")+Q(".107")**2/2)
    e = Q(8, 10**11)
    assert Q("1.049") < lower < upper < 24
    assert (1-e)*lower-Q(".0000005") > Q("1.04")
    assert (1+Q("1.1")*e)*e*24 < Q(2, 10**9)


def terminals():
    assert H-1 < Q(10**7, 221) < H
    assert Q(67, 150)*10**7+2+3*H+LOW <= DIRECT
    assert 4370000+2+3*H+HIGH <= DIRECT
    assert 4470000+220+H+HIGH <= DIRECT
    assert MAX//H == 53 and 2*53*H > 3852000
    small = [1400000, 1500000]
    assert sum(extra_slots(small, [], HIGH)) == 35
    assert sum(extra_slots(small, [18, 81], HIGH)) == 60
    assert sum(extra_slots(small, [49, 50], HIGH)) == 35
    assert fits((1400000+8*H, 1500000+22*H, 30*H), 18, HIGH)
    assert 2900000+61*H+HIGH > 6245000-(1900000-1500000-6*H)
    for T, reserve in ((small, HIGH), ([2220000, 2230000], LOW),
                       ([530000, 540000, 550000, 560000], HIGH),
                       ([1350000, 1390000, 1410000, 1100000], HIGH)):
        for profile in ([], [49, 50], [18, 81], [18, 32, 49], [27, 72]):
            ext = extra_slots(T, profile, reserve)
            if ext is None or not sum(ext):
                continue
            k = 3 if len(T) == 2 else 1
            R = merge(ext, k)
            assert k <= len(R) <= 4 and len(R)+len(T) >= 5
            assert sum(R) == H*sum(ext)
            assert extra_slots(T+R, profile, reserve) == (0, 0, 0)
            assert extra_slots(T+R+[H], profile, HIGH) is None


if __name__ == "__main__":
    reserve_errors()
    absolute_tail()
    quartets()
    terminals()
    disjoint_transfer()
    assert gain() > Q(".01424")
    assert Q("3.5411")-Q(".00809")-Q("2.29311") == Q("1.23990")
    assert Q("3.5411")-Q(".01424")-Q("2.29311") == Q("1.23375")
    print("Adaptive budget checks passed.")
