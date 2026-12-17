"""Exact checks for FACTOR_CONTRAST.md, independent of the Lean build."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, prod
from functools import lru_cache

from test_band_correlation import LEVEL, LOW, Z, log_bounds
from test_parity_sieve import X, prime, subsets, witnesses

KAPPA = Q(991, 1000)
MIN = (LEVEL-Z)/3
MAX = (LEVEL-LOW)/3
RATIO = Q(553, 2)


def buchstab():
    # Bound the integral of the negative part of omega - 0.56 on [2,3].
    # Each endpoint minimum is valid throughout by concavity of log.
    w = Q(56, 100)
    grid = [2+Q(i, 20) for i in range(21)]
    lo = [(1+(log_bounds(u-1)[0] if u > 2 else 0))/u for u in grid]
    loss = sum(max(0, w-min(x, y)) for x, y in zip(lo, lo[1:]))/20
    assert loss < Q(12, 1000) < 1+log_bounds(Q(2))[0]-3*w
    # The tangent to 1+log(u-1) at 2.76 stays below 0.568*u.
    for u in (2, 3):
        v = Q(176, 100)
        assert 1+log_bounds(v)[1]+(u-1-v)/v < Q(568, 1000)*u
    # The rough count at the original cutoff decreases across the interval.
    x = Q(197, 100)
    l, h = log_bounds(x)
    assert 1/x < l and (1+h)/Q(594, 1000) < Q(2826, 1000)
    return loss


def constants():
    assert Q(4499, 10000) > KAPPA*Q(4539, 10000)
    assert 2*log_bounds(LEVEL/Z-1)[1]/LEVEL < Q(4539, 10000)
    assert MIN == Q(22, 300) and MAX == Q(757, 10000)
    assert Q(594, 1000)-Z > 5*MAX
    assert Q(594, 1000)-2*Z > 2*MIN
    assert Q(596, 1000)-2*LOW < 3*MIN
    level = Q(2169, 10000)
    u = Q(9222, 1000)
    assert 2 < level/MIN < 3 and 2/level < u
    g = Q(3615, 100000)
    assert log_bounds(Z/LOW)[1] < g
    i = Q(16168, 100000)
    assert i < log_bounds(Z*(LEVEL-LOW)/(LOW*(LEVEL-Z)))[0]/LEVEL
    gamma = Q(32724, 100000)
    assert 2*log_bounds(LEVEL/LOW-1)[1]/LEVEL-Q(45, 100) < gamma
    pair = Q(507, 100000)
    assert g*g/2*Q(568, 1000)/MIN < pair
    band = RATIO*(gamma-KAPPA*(3*Q(56, 100)*i-pair))+KAPPA*(1+g)*u
    assert band < 27
    i_upper = Q(16169, 100000)
    assert log_bounds(Z*(LEVEL-LOW)/(LOW*(LEVEL-Z)))[1]/LEVEL < i_upper
    residual = RATIO*(gamma-KAPPA*3*Q(56, 100)*i)
    rough = KAPPA*((1+g)*u+pair*RATIO+3*Q(8, 1000)*i_upper)
    assert residual < Q(1606, 100) and rough < Q(1087, 100)
    assert residual+rough < 27
    # The volumes use the worst admissible cofactor exponents.
    lower, upper = Q(594, 1000), Q(596, 1000)
    left, right = LEVEL/3, Z
    width = right-left
    removed = 2*right-(lower-Z)
    area = width*(right-(LEVEL-right)/2)/2-removed**2/4
    assert area == Q(2691, 10**6)
    assert area*(3/upper)**3 > Q(343, 1000)
    base = Q(176, 1000)
    for r, c in product([base, right], [lower, upper]):
        t = (LEVEL-r)/2
        assert Q(52, 1000) <= c-r-3*t <= r-t
    volume = (right-base)*Q(52, 1000)**2/12
    assert volume*(4/upper)**4 > Q(108, 10000)
    full = RATIO*(Q(2826, 1000)-Q(45, 100)-KAPPA*Q(3538, 10000))
    full += Q(45, 100)+KAPPA*u
    assert full < 570
    print('Upper comparisons for the band and full remainder:', float(band), float(full))


def incidence():
    # Weighted common-neighbor assertion and the opposite column bound.
    rows = (11, 13, 17, 19, 23)
    cols = (3, 5, 7, 9, 10, 12, 14)
    v = {p: Q(p, sum(cols)) for p in cols}
    w = {r: Q(1, r) for r in rows}
    bad = {r: {p for p in cols if (p+r) % 4 != 0} for r in rows}
    k = 3
    d = min(sum(v[p] for p in bad[r]-s)
            for s in subsets(cols) if len(s)<k for r in rows)/2
    assert d > 0
    common = []
    for T in combinations(cols, k):
        A = {r for r in rows if set(T) <= bad[r]}
        common.append(sum(w[r] for r in A))
        score = {r: 2+sum(-1 if p in bad[r] else 2 for p in T) for r in rows}
        cost = -min(sum(score[r] for r in h) for h in subsets(rows))
        assert len(A) <= cost
    assert max(common) >= d**k*sum(w.values())


@lru_cache(maxsize=None)
def mesh_left(r, lo, hi):
    # Return the 1000th power of the left endpoint of a full cell.
    y = X**lo
    step = Q(101, 100)**1000
    z = r**1000
    while y*step <= X**hi:
        if y <= z < y*step:
            return y
        y *= step
    return None


def exact_jf(p, q, j, f):
    if not (prime(j) and prime(f)):
        return False
    cells = (mesh_left(p, 205, 206), mesh_left(q, 230, 240), mesh_left(j, 250, 260))
    if None in cells:
        return False
    t = f**1000*prod(cells)
    return (X//2)**1000 <= t < (3*X//5)**1000


def filter_and_transfer():
    # Keep p and q. Moving c by their product changes the quotient by ab.
    a, b, p = 10501, 11617, 12601
    rows = []
    for c, q in zip(witnesses(), (40283, 40387, 41351)):
        for h in range(10):
            d = c+h*p*q
            t = a*b*d+2
            assert t % (p*q) == 0
            u = t//(p*q)
            # Every required j at X=10**20 is between 100000 and 160000.
            # Even quotient is immediately excluded.
            J = int(u % 2 and any(u % j == 0 and exact_jf(p, q, j, u//j)
                                  for j in range(100001, 160000, 2)))
            if h == 0:
                assert J
            if h % 2:
                assert not J
            rows.append((d, J, Q(1+h%3)))
    theta = sum(j*w for _, j, w in rows)/sum(w for _, _, w in rows)

    def contrast(f):
        return sum(w*(j-theta)*f(d) for d, j, w in rows)

    def H(d):
        return Q(d % 37-19, 3)

    def U(d):
        return (1-sum(d % r == 0 for r in (3, 5, 7)))**2

    assert 0 < theta < 1 and contrast(lambda _: 1) == 0
    assert contrast(H) == contrast(lambda d: H(d)-KAPPA*U(d))+KAPPA*contrast(U)
    # Independent exhaustive transfer with nonzero error and fractional filters.
    for j, g, r, q, e, k in product((0, Q(1, 3), 1), range(-2, 4), range(4),
                                    range(4), range(3), range(3)):
        if r <= g+e and r <= q+k:
            assert j*(g+e) <= j*q+g-r+k+2*e
    for n in range(20):
        assert n <= 1+comb(n, 2)


def supports():
    # Integer test of the split just below the third prime.
    for S in subsets([3, 5, 7, 11, 13]):
        if len(S) < 3:
            continue
        p, q, r = sorted(S, reverse=True)[:3]
        n = prod(S)
        for t in subsets(S):
            x = prod(t)
            assert x >= r or n//x % (p*q*r) == 0


if __name__ == '__main__':
    loss = buchstab()
    assert 0 < loss
    constants()
    incidence()
    filter_and_transfer()
    supports()
    print('Checked rough counts, common columns, quotient filters, transfers and support.')
