"""Exact checks for ACTIVE_PAIRS.md. Run from the checks folder."""
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement
from math import comb, factorial
from test_joint_counts import SCALE
from test_mobius_tail import log_upper


def level_gain(n=30000):
    # a in [2/15,1/6], b between (5/8-a)/4 and a.
    assert n % 120 == 0
    d = 280*n
    total = 0
    for i in range(2*n//15, n//6):
        # Upper enclosure for the old level and lower for both new ones.
        old = min(20*(8*n+3*(i+1)), 28*(7*n-6*i))
        for j in range((5*n//8-i+3)//4, i):
            pair = min(140*(n+i+j), 140*(2*n-3*(i+j+2)))
            triple = min(20*(8*n+3*i), 35*(5*n+3*(j-i-1)))
            new = max(pair, triple)
            if new <= old:
                continue
            # At fixed a+b the gain increases with new and decreases
            # with old. Then use the smallest a+b in both differences.
            v = 280*(i+j)
            assert old > v
            total += 2*d*(new-old)*SCALE//(i*(j+1)*(old-v)*(new-v))
    bound = Q(total, SCALE)
    print("Lower sum for the extra subtraction", float(bound))
    assert bound > Q("0.0017798")
    assert Q("1.24799")-bound < Q("1.24622")


def density_gap():
    # y*rho(y) is the integral from y-1 to y of the decreasing rho.
    n = 1000
    a = [SCALE]*(n+1)
    window = n*SCALE
    for i in range(n+1, 8*n+1):
        a.append((window+i-1)//i)
        window += a[-1]-a[-n-1]
    eps = Q(2, 10**8)
    assert 4*Q(a[-1], 9*SCALE) < eps
    mult = 1+Q(5, 10**8)
    assert mult*(1-eps) >= 1+eps
    err = mult*(1+eps)-(1-eps)
    assert log_upper(Q(12, 5)) < Q(".88")
    assert log_upper(Q(221*6, 25)/32)+5*log_upper(Q(2)) < 4
    assert err*Q("2.2932")*221*Q(".88")*4 < Q(".00017")
    assert Q(".570499")+Q(".000001") == Q(".5705")
    # Lower sums in units of log_Z. For i,j positive the rectangle
    # ending at (1+i/n,1+j/n) is inside if 2*n+i+j <= 221*B*n.
    n = 1000
    prefix = [0]
    for i in range(1, 54*n):
        prefix.append(prefix[-1]+SCALE//(n+i))
    for B, k in [(11, 1), (30, 2), (73, 3), (190, 4)]:
        end = 221*B-2*n
        lower = sum(prefix[end-i]//(n+i) for i in range(1, end))
        assert mult*k*(k-1) < Q(lower, SCALE)
    assert 9*Q(1, 221) < Q(".041")
    assert Q(67, 150)+Q(".011")+Q(".041") < Q(".499")


def ramp(a):
    # All exponents, function values and scores are in thousandths.
    return 20*max(0, 240-a)-19*max(0, 200-a)


def score(active):
    return sum((-1)**(j+1)*sum(ramp(sum(t)) for t in combinations(active, j))
               for j in range(len(active)+1))


def charge(a, b):
    # Six times the charge in thousandths.
    if a+b <= 200:
        return 0
    s, g = ramp(a)+ramp(b), ramp(a+b)
    return max(0, 6*(s-1000-g), 3*s-2000-4*g)


def charges():
    for a in range(1, 241):
        for b in range(a, 241):
            c = charge(a, b)
            assert 0 <= c <= 6000 and 6*score((a, b)) <= c
            assert not c or 200 < a+b < Q(1340, 3)
    # A grid, including the exact knots and neighbors of the knots.
    pts = sorted(set(range(5, 241, 5)) | {99, 101, 199, 201, 239})
    for a, b, c in combinations_with_replacement(pts, 3):
        pairs = [(a, b), (a, c), (b, c)]
        assert 6*score((a, b, c)) <= sum(charge(*p) for p in pairs)
    # A surviving obstruction even when the small-prime counts are zero.
    assert score([55]*4) == 380 and charge(55, 55) == 0


def placement():
    # All labels in thousandths here. Always leave the stated margin.
    def band(a, b, us):
        for t in (240, 220, 190, 170, 140, 106, 85, 73, 60, 40, 30, 24, 18, 14, 11):
            d = t+41
            if a+b+d <= 499:
                return t
            if any(b+1 <= u and 2*u+a+2*d <= 999 and
                   2*u+5*a+2*d <= 1999 for u in us):
                return t
        raise AssertionError((a, b, us))

    # Both types of exact factorization give the same enlargement.
    for us in ([232, 768], [232, 331, 437]):
        assert band(210, 218, us) == 106
    assert band(210, 218, [450, 550]) == 30
    assert charge(210, 218) > 0
    assert band(140, 150, [180, 820]) == 190
    assert band(140, 150, [180, 320, 500]) == 190
    assert band(140, 150, [450, 550]) == 140
    assert charge(140, 150) > 0
    # Compare ordered residual marks with explicit deletion of the pair.
    for A in [(6, 12, 15, 23, 45, 210, 218), (8, 118, 130, 170),
              (200, 201, 203), (51, 52, 99, 103, 199, 207)]:
        for i, j in combinations(range(len(A)), 2):
            a, b = A[i], A[j]
            if not charge(a, b):
                continue
            t = band(a, b, [232, 331, 437])
            rest = [x for l, x in enumerate(A) if l not in (i, j)]
            k = sum(x <= t-Q(1000, 221) for x in rest)
            h = sum(u+v <= t for l, u in enumerate(rest)
                    for e, v in enumerate(rest) if l != e)
            assert h == 2*sum(u+v <= t for u, v in combinations(rest, 2))
            assert h <= k*(k-1)


def eight_factor_cost():
    # The direct test permits enough additional products to make
    # every charge nonpositive for the whole interval [0.05, 0.067].
    for j, B in ((4, 190), (5, 106), (6, 40)):
        assert j*67+B+41 <= 499
    assert 2*67 <= 200 and 5*50 > 240
    assert -1000+8*ramp(50)-28*ramp(2*67)+56*ramp(3*50) < 30000
    assert Q(1000, 1000-8*67) < Q(5, 2)
    assert Q(1000, 240)-Q(1000, 1000-8*50) <= Q(5, 2)
    assert log_upper(Q(67, 50)) < Q(".293")
    assert 30*4*Q(5, 2)*Q(".293")**8/factorial(8) < Q(42, 10**8)


def four_factor_cost():
    assert Q(3*999+1999, 8000)-Q(".041")-Q(".001") == Q(".5825")
    assert Q(8, 5) > Q(4, 3)+Q(4, 30)
    assert Q(18, 190) < Q(".095")
    assert log_upper(Q(6, 5)) < Q(".183")
    assert Q(4, 6)*5/Q(".24")*Q(".183")**2*Q(".095")**2/80 < Q(".000053")
    A = [80, 223, 223, 223]
    assert sum(A)+251 == 1000
    assert 6*score(A)-sum(charge(*p) for p in combinations(A, 2)) == 6*30
    assert Q(".570445")+Q(".000053")+Q(42, 10**8)+Q(".000001") < Q(".5705")


def iteration():
    # The balanced neighbor has no usable exponent in (5).
    assert 2*490+2*52 > 999
    assert 6*score([130]*4)-6*charge(130, 130) == -6*1960
    assert charge(60, 60) == 0
    assert 7*60 <= 447 < 8*60
    assert 4*60+190+41 <= 499 < 4*60+220+41
    assert 4*61+106+41 <= 499 and 106 < 2*59 < 2*61 < 190
    assert [score([60]*k) for k in range(4, 9)] == [760, 3100, 7840, 15800, 27800]
    # The resulting score is concave in 1/F since the seven-factor
    # positive part is subtracted. Check both endpoints of the interval.
    for reciprocal in (Q(1, 16), Q(1, 12), Q(0)):
        v = {}
        for k in range(4, 9):
            terms = [760*(1-(k-4)*(k-5)*reciprocal)
                     for _ in combinations(range(k), 4)]
            assert len(terms) == comb(k, 4)
            v[k] = score([60]*k)-sum(terms)
        assert v[4] == 0 and v[5] < 0 and v[6] < 0
        final = v[8]-8*max(0, v[7])
        if reciprocal:
            assert final >= 7800
        else:
            assert final == -25400


if __name__ == "__main__":
    density_gap()
    charges()
    placement()
    iteration()
    eight_factor_cost()
    four_factor_cost()
    level_gain()
    print("Active-pair checks passed.")
