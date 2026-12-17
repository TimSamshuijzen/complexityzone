"""Exact finite checks for PARITY_SIEVE.md. Run with python3 -B."""
from fractions import Fraction as Q
from itertools import combinations
from math import comb, gcd, isqrt, prod

X = 10**20


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n)+1))


def witnesses():
    # The columns are q, d, e, the q and d mesh indices and factors of c.
    a, b, p = 10501, 11617, 12601
    rows = [
        (40283, 109619, 919147, 1, 9, (243709, 1720289)),
        (40387, 134341, 750679, 1, 29, (389, 1081521607)),
        (41351, 142897, 815819, 3, 35, (497947214423,)),
    ]

    def mesh(n, h, k, j):
        # Left endpoint X^(h/1000) * (101/100)^j, full mesh intervals only.
        left = Q(X**h)*Q(101,100)**(1000*j)
        right = left*Q(101,100)**1000
        assert left <= n**1000 < right <= X**k
        return left

    assert X**201 < a**1000 < X**202 and X**203 < b**1000 < X**204
    cases = []
    samples = []
    for q,d,e,i,j,factors in rows:
        U = mesh(p,205,206,0)*mesh(q,230,240,i)*mesh(d,250,260,j)
        assert Q(X,2)**1000 <= U*e**1000 < Q(3*X,5)**1000
        assert all(prime(r) for r in (a,b,p,q,d,e)+factors)
        c = prod(factors)
        m, t = a*b*c, p*q*d*e
        assert X//2 <= t < 3*X//4 and m+2 == t
        assert len(set((a,b)+factors)) == len(factors)+2
        assert (a*b)**2 < m and min(factors) > 100
        if min(factors) <= 10000:
            assert min(factors) == 389
            cases.append('excluded')
        else:
            assert 1 <= len(factors) <= 2
            cases.append(1-(-1)**len(factors))
        samples.append(c)
    assert cases == [0, 'excluded', 2]
    return samples


def subsets(s):
    return [frozenset(t) for i in range(len(s)+1) for t in combinations(s,i)]


def phi(s):
    return prod(p-1 for p in s)


def eta(c,s):
    failures = sum(c%p != 0 for p in s)
    direct = prod((p-1)*int(c%p == 0)-1 for p in s)
    assert direct == (-1)**failures*prod(p-2 for p in s if c%p == 0)
    return direct


def check_projection(sample):
    def discrepancy(s):
        return phi(s)*sum(c%prod(s)==0 for c in sample)-len(sample)

    cache = {}

    def moment(s):
        if s not in cache:
            actual = sum(eta(c,s) for c in sample) - (0 if s else len(sample))
            inverse = sum((-1)**len(s-t)*discrepancy(t) for t in subsets(s))
            assert actual == inverse
            cache[s] = actual
        return cache[s]

    # Signed tensor coefficients are a test of the identities. These are
    # not a numerical approximation to the analytic sieve weights.
    # With X=10^20 the mask y <= X^.3858 is y^250 <= 10^1929.
    us = subsets([3,5,7])
    vs = subsets([5,11,13,17,19,389])
    raw = low = high = small = Q(0)
    examples = 0
    for u in us:
        for v in vs:
            if u & v or prod(u)**50 > 10**48 or prod(v)**50 > 10**372:
                continue
            scale = Q((-1)**len(u|v),phi(u|v))
            block = scale*discrepancy(u|v)
            lo = hi = Q(0)
            for d in subsets(u):
                for e in subsets(v):
                    value = scale*moment(d|e)
                    if (prod(d)*prod(e)**2)**250 <= 10**1929:
                        lo += value
                    else:
                        assert prod(e)**500 > 10**1689
                        assert prod(d|e)**500 > 10**1929
                        hi += value
            assert block == lo+hi
            if (prod(u)*prod(v)**2)**250 <= 10**1929:
                assert hi == 0
                examples += prod(u|v)**100 > X**19
            if prod(u|v)**100 <= X**19:
                small += block
            raw += block
            low += lo
            high += hi
    assert examples > 0 and high and low
    assert (raw-small)-high == low-small
    return raw


def check_band(sample):
    # 8009 belongs to the single-prime band at X = 10^20.
    ell = 8009
    assert prime(ell) and 10**1929 < ell**500 and ell**5 <= X
    tests = [t for t in subsets([3,5,7,11,13]) if (ell*prod(t))**50 <= 10**420]
    weights = {t: (-1)**len(t)*(len(t)+1) for t in tests}
    gamma = sum(Q(weights[t],phi(t)*(ell-1)) for t in tests)
    for c in sample+[ell,3*ell,5*7*ell,11*13*ell]:
        # Include every subset containing the large prime.
        projected = sum(Q(weights[t]*eta(c,h|{ell}),phi(t)*(ell-1))
                        for t in tests for h in subsets(t))
        F = sum(weights[t] for t in tests if c%prod(t)==0)
        centered = int(c%ell==0)-Q(1,ell-1)
        assert projected == centered*F
        singleton = gamma*eta(c,{ell})
        assert projected-singleton == centered*(F-(ell-1)*gamma)


def check_majorant():
    for m in range(14):
        for j in range(0,12,2):
            assert sum((-1)**i*comb(m,i) for i in range(j+1)) >= int(m==0)
    primes = [p for p in range(7,150) if prime(p)]
    # The diagonal sum and the local mean agree for the large-prime square.
    T = [frozenset(p for p in primes if n%p == 0) for n in range(1,150)]
    T = sorted({s for s in T if prod(s)<150},key=prod)
    G = sum(Q(1,phi(s)) for s in T)
    coeff = {d: prod(d)*(-1)**len(d)*sum(Q(1,phi(s)) for s in T if d<=s)/G
             for d in T}
    assert coeff[frozenset()] == 1 and max(map(abs,coeff.values())) == 1
    assert sum(coeff[d]*coeff[e]/prod(d|e) for d in T for e in T) == 1/G
    for h in T:
        assert sum(coeff[d]/prod(d) for d in T if h<=d) == (-1)**len(h)/(phi(h)*G)
    assert G >= Q(1,2)*Q(2,3)*Q(4,5)*sum(Q(1,n) for n in range(1,150))
    # Coprime congruences for the odd part of the complementary sieve.
    for r in (1,3,5,7,15):
        for d in (1,2,7,11,77):
            if gcd(r,d)==1:
                assert sum(n%r==0 and (n+2)%d==0 for n in range(r*d)) == 1


def constants():
    assert 412+202+Q(3858,10) < 1000
    assert 412+5*202+4*48+Q(3858,10) < 2000
    assert 406+420+2*86 == 998
    assert Q(1,400000)<Q(100,315)*Q(2,411)*Q(2,47)*Q(2,51)
    ratio = Q(120,86)*400000
    assert ratio*(Q(100,21)-Q(9,20))+Q(9,20) < 2410000
    assert Q(20000,2169)-Q(9,20)<9
    assert 2*Q(95,1000)/Q(42,100)>Q(9,20)


if __name__ == '__main__':
    constants()
    c = witnesses()
    extra = [1,3,5,7,11,3*11*13,5*17*19,7*389,11*13*19*389]
    total, initial, complement = (check_projection(s) for s in (c+extra,c,extra))
    assert total-initial == complement
    check_band(c+extra)
    check_majorant()
    print('Checked 3 prime-product positions, signed projections, majorant and bounds.')
