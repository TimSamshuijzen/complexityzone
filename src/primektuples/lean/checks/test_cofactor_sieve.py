"""Independent short-product counts, large witnesses and rational constants."""
from fractions import Fraction as Q
from itertools import combinations
from math import factorial, isqrt, prod

from test_companion_counts import data


def constants():
    # Integral of (h-x)*x^2/4, also the integral of (h-2u-d-r)_+
    # over nonnegative u,d,r by a change of variables.
    h = Q(1, 40)
    volume = (h*h**3/3-h**4/4)/4
    assert volume == h**4/(2*factorial(4))
    gain = 4*Q(40, 7)*Q(40, 13)**2*Q(80, 13)**2*Q(400, 49)*volume/10
    strip = 24*8*Q(40, 9)**4*Q(3375, 64)*volume/1200
    assert gain > Q(1, 20000) and strip > Q(1, 40000)
    print("Rational lower bounds", gain, strip)


def side(n, ps):
    trials = [p for p in ps if p*p<n]
    pairs = list(combinations(trials, 2))
    other = [prod(factors) for k in range(2, len(trials)+1)
             for factors in combinations(trials, k) if prod(factors)**2<n]
    return n, trials, pairs, other


def directed(X, m, t):
    n, trials, low, _ = m
    v, keys, high, composite = t
    upper = wide = split = 0
    for a in trials:
        def hit(b):
            return b*X < a*v

        def mark(b):
            return 3*(hit(b) and a*b*b>X)

        upper += sum(mark(b) for b in keys) + 2*sum(hit(f) for f in composite)
        for c, d in high:
            if a*c*d <= X:
                upper += 2
                e = v//(c*d)
                if d < e < c*d:
                    upper += max(0, 2*hit(c)+2*hit(d)-mark(d))
    for c, d in high:
        e = v//(c*d)
        if e < c*d:
            w = sum(a*b < n//(a*b) and a*b <= X//(c*d) for a, b in low)
            wide += w
            split += w*(d<e)
    return upper, wide, split


def finite(x, records):
    X = x+2
    # Deliberately compute the entire factor list by prime multiples.
    factors = [[] for _ in range(X+1)]
    for p in range(3, X+1, 2):
        if not factors[p]:
            for n in range(p, X+1, 2*p):
                factors[n].append(p)
    totals = {beta: [0]*8 for beta in (15, 20)}
    for n in range(3, x+1, 2):
        left, right = factors[n], factors[n+2]
        if prod(left)!=n or prod(right)!=n+2:
            continue
        least = min(left[0], right[0])
        if least**20<=X**3:
            continue
        m, t = side(n, left), side(n+2, right)
        N = int(len(left)==len(right)==1)
        i, j = len(m[1]), len(t[1])
        A, B = i+len(m[3]), j+len(t[3])
        base = 3-2*(i+j)+2*(len(m[2])+len(t[2]))-A-B-A*B+2*(A*j+B*i)
        K = base-2*(i*len(t[2])+j*len(m[2]))
        upper, wide, split = map(sum, zip(directed(X,m,t), directed(X,t,m)))
        old = base-upper
        assert old<=K and 9*K+2*max(wide,3*split)<=27*N
        row = [1,N,K,old,wide,split,3*old+2*split,9*old+2*max(wide,3*split)]
        for beta in totals:
            if least**100>X**beta:
                totals[beta] = [a+b for a,b in zip(totals[beta],row)]
    for beta, values in totals.items():
        record = records[x,beta]
        assert values==[record[k] for k in ('rows','N','K','old','I','J','linear','corrected')]


def witnesses():
    # Exact power comparisons at X = 10^20 avoid rounding the narrow boxes.
    X = 10**20

    def verify(left, right, gap):
        m, t = prod(left), prod(right)
        assert t-m==gap and X//10<min(m,t)<max(m,t)<9*X//10
        assert len(set(left+right))==len(left+right)
        for p in left+right:
            assert p>2 and p%2 and all(p%d for d in range(3,isqrt(p)+1,2))
        return m, t

    for tail, e, gap in [([39503,478169521],127270511,2),
                         ([23892898034293],160984717,-2)]:
        a,b,q,p = 1013,1031,100003,1550027
        left, right = [a,b]+tail, [q,p,e]
        m,t = verify(left,right,gap)
        assert 1000<a<b<min(tail) and a*b<p and p*p<10**13
        assert 10000<q<10**6 and q<p<e<q*p and (a*b)**2<m
        assert directed(X,side(m,left),side(t,right))[2]>=1

    for left,right,bad in [
        ([13109,14593,110474831503],[15329,40343,72223,473173],False),
        ([479,13463,14869,170968283],[15077,46901,91453,253501],True),
    ]:
        m,t = verify(left,right,2)
        p,q,d,e = right
        a,b = [f for f in left if 10000<f<p]
        assert 10000<a<b<p and (a*p)**2<10**17
        assert p*p<10**9<q*q and q<d<e and e*e<t
        assert min(left)>100 and (min(left)<=10000)==bad
        extra = [f for f in left if f not in (a,b) and f<=10000]
        assert extra==([479] if bad else [])
        assert all(m//(a*b)%f==0 for f in extra)


def check():
    prev = {r['x']:r for r in data('ordered_trials.csv') if r['end']==r['x']}
    records = {}
    for r in data('cofactor_sieve.csv'):
        x, beta, u = r['x'], r['beta_pct'], r['u']
        assert (x,beta) not in records
        records[x,beta] = r
        assert u**100<=(x+2)**beta<(u+1)**100
        assert r['old']<=r['K'] and 0<=r['J']<=r['I']
        assert r['linear']==3*r['old']+2*r['J']
        assert 3*r['linear']<=r['corrected']<=27*r['N']
        if beta==20:
            assert r['K']+r['J']<=3*r['N']
            assert all(r[k]==prev[x][k] for k in ('rows','N','K'))
            assert r['old']==prev[x]['short']
    assert set(records)=={(10**j,b) for j in range(4,10) for b in (15,20)}
    for x in (10000,100000,1000000):
        finite(x,records)
    print("Checked all",len(records),"samples and four large witnesses")


if __name__=="__main__":
    constants()
    witnesses()
    check()
