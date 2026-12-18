"""Outward bounds and finite tests for SAME_PARITY.md."""
from fractions import Fraction as Q
from itertools import product
from math import gcd, prod
from test_joint_counts import log_bounds, SCALE


def sign_cases():
    # An exponent in (.15,.2] is marked. Test all signs independently.
    for k in range(1, 7):
        for signs in product([-1, 1], repeat=k):
            for marks in range(min(k, 5)+1):
                if k <= 4 and marks == k:
                    continue
                exceptional = signs.count(1)
                if prod(signs) == -1:
                    assert marks <= (2*(k == 3)+marks*(k == 5)
                                     +exceptional*marks*(k in (2, 4, 6)))
                if prod(signs) == 1:
                    assert k in (1, 2, 4, 6) or (k in (3, 5) and exceptional)
    # Totals are measured in units of .001. The cutoff on the
    # complementary factors is a strict lower bound.
    for p in range(151, 201):
        bound = 1000-p
        assert p*4 <= bound and bound <= 850
        assert 4*(600-p) >= 2*bound and 4*(600-p) <= 4*bound
        for c in range(200, bound//4+1):
            assert c >= p and c <= 250
            assert 500+Q(c, 2) >= 600 >= p+2*c
            assert 500+Q(c, 2)-p-c <= 3*c
        for k in range(1, 6):
            if k*(bound//4+1) <= bound:
                assert k <= 3


def local_factors():
    # Local divisor identities and correlations for small characters.
    for q in (3, 5, 7, 11, 13, 17, 19, 23):
        def chi(x):
            if x % q == 0:
                return 0
            return 1 if pow(x, (q-1)//2, q) == 1 else -1
        for p in (3, 5, 7, 11):
            if q == p:
                continue
            t = Q(1, p)
            h = chi(p)
            a = (1+h)*t-h*t*t
            b = t*(1-h*t)
            assert 1-a-b == (1-2*t)*(1-h*t)
            assert 1-3*t <= 1-a-b <= 1
            for r in range(1, 12):
                f = lambda i: sum(h**j for j in range(i+1))
                assert (1+h)*f(r)-h*f(r-1) == f(r+1)
        # Exact integer check of the shifted character Gram matrix.
        for r, s in product(range(1, q), repeat=2):
            c = sum(chi(r*t-2)*chi(s*t-2) for t in range(1, q))
            assert c == (q-2 if r == s else -1-chi(r*s))
        assert sum(chi(x-2) for x in range(1, q)) == -chi(-2)
    for d, e in product(range(1, 40, 2), repeat=2):
        if gcd(d, e) == 1:
            assert sum(t % d == 0 and (t+2) % e == 0 for t in range(d*e)) == 1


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
        # Checks for the uniform residual bounds in (11).
        if k == 2:
            assert high[17*n//3] < Q("1.541")*SCALE
        if k == 3:
            assert high[4*n] < Q(".15")*SCALE
            assert high[17*n//3] < Q(".60")*SCALE
        if k == 5:
            assert high[17*n//3] < Q(".001")*SCALE
        if k == 4:
            assert high[17*n//3] < Q(".05")*SCALE
            h4 = h
    assert masses[2][1]+masses[4][1] < Q(".13691")
    assert sum(b for _, b in masses[2:]) < Q(".14159")
    assert masses[0][0] > Q("1.73459") and masses[1][1] < Q(".8669")

    def lo(a, b):
        return Q(log_bounds(Q(a, b))[0], SCALE)

    # Parameters of the lower sieve at the mark and its two losses.
    total = tail = 0
    size = 20*n//3
    for i in range(n, 4*n//3):
        log_lower = log_bounds(Q(size//2-i-1-n, n))[0]
        total += log_lower*size//((i+1)*(size//2-i))
        tail += -(-h4[size-i]*size//(i*(size-i-1)))
    mark = Q(".6836")*Q(total, SCALE)
    tail = Q(tail, SCALE)
    print("Signed lower and five-slot integral", float(mark), float(tail))
    assert mark > Q(".09296") and tail < Q(".01389")
    assert Q(".09296")-Q("3.546")*Q(".01389") > Q(".0437")
    assert 2*lo(7, 3)*Q("1.6094") > Q("2.72728")
    assert Q("2.72728")-Q("3.546")*Q(".13691") > Q("2.2417")

    def balanced(y):
        # s = t/y <= 4. The lower function increases up to s=4.
        ans = 0
        for i in range(n//3, n//2):
            t = min(Q(3, 5), 1-Q(i+1, n))
            v = t/y-1
            r = 2*log_bounds(v)[0]*n/(t*(i+1)*(n-i-1))
            ans += int(r)
        return Q(ans, SCALE)

    l0 = 4*lo(17, 7)-Q(256, 7*16*3*56)
    r0 = 4*lo(15, 7)-Q(256, 7*16*3*56)
    l1 = balanced(Q(".15"))
    r1 = balanced(Q(1, 6))
    print("Profile lower bounds", float(l0), float(l1), float(r0), float(r1))
    assert l1 > Q("2.49448") and r1 > Q("2.13814")
    m = Q(log_bounds(Q(2))[1], SCALE)
    for h, fee in [(Q("2.29311"), Q("4.13762")), (Q("1.6094"), Q("1.72029"))]:
        v = (h-m)*l0+l1-Q("3.51162")-Q("3.546")*Q(".14159")
        print("Lower bound", float(v))
        assert v > fee
    u = Q("3.824102")-Q(".00615")-Q(".00551")
    r = (Q("1.73459")-m)*r0+r1-u-Q("3.825")*Q(".07565")
    print("Reversed lower bound", float(r))
    assert r > Q("1.19707")
    assert Q(".6838")*u+Q(".8669")*Q("3.51162") < Q("5.6512")


def sharp():
    # Ignore the positive gain on the final interval (.2, (1-a)/4].
    # Lower sums on .15 <= a <= .2. The log argument is decreasing.
    n = 120000
    mass = 0
    for i in range(3*n//20, n//5):
        h = Q(4*(3*n//5-i-1), n-i-1)-1
        mass += 2*n*log_bounds(h)[0]//((i+1)*(3*n//5-i))
    value = Q(".6836")*Q(mass, SCALE)
    print("Mass with two to four factors", float(value))
    assert value > Q(".0548074")


def thresholds():
    assert 4*(1+4*Q(".15")) <= Q(80, 3)*Q(".45")
    assert 4*(1+4*Q(".60")+6*Q(".001")) <= Q(80, 3)*Q(".60")
    assert 4*(Q("1.541")+Q(".05")) <= 22*Q(".30")
    assert Q(".0437")-Q(80, 3)*Q(".001") > 2*Q(".0085")
    assert Q(".0437")*Q(3, 80) > Q(".001638")
    assert Q("2.2417")+Q(".0437")/2 > Q("2.2635")
    assert Q("5.9252")-Q("5.6512") == Q(".274")
    # Mean logarithm in the squarefree divisor sum of the upper sieve.
    assert 3*Q(".01") < Q(".10") and Q(".5")+2*Q(".10") < 1


if __name__ == "__main__":
    sign_cases()
    local_factors()
    short_lists()
    sharp()
    thresholds()
    print("Same-parity checks passed.")
