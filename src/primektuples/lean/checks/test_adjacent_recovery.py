"""Two separate short passes, group bounds and the constant in ADJACENT_RECOVERY.md."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from math import ceil, isqrt, log

from test_companion_counts import data


def constant():
    # u=A-1/5, v=N-1/5, 0<u<v<h. Integrate monomials u^i v^j
    # after expanding (h-v)*u*(u+4h-2v).
    h = Q(1,40)
    def moment(i,j):
        return h**(i+j+2)/((i+1)*(i+j+2))
    integral = sum(k*(h*moment(i,j)-moment(i,j+1))
                   for i,j,k in ((2,0,1),(1,0,4*h),(1,1,-2)))
    assert integral==Q(2,15)*h**5
    bound = 4*Q(40,9)**4*Q(80,17)*Q(100,9)*integral
    assert bound>Q(1,10000)
    print("Rational lower bound",bound)


def finite(x,records):
    X = x+2
    width = ceil(log(X))
    u = 1
    while (u+1)**5<=X:
        u += 1
    assert u>=3 and width<=6*(u+1)
    least = list(range(X+1))
    for p in range(2,isqrt(X)+1):
        if least[p]==p:
            for n in range(p*p,X+1,p):
                least[n] = min(least[n],p)

    def trials(m):
        k,ps = m,[]
        while k>1:
            p = least[k]
            k //= p
            if p<=u or k%p==0:
                return None
            if p*p<m:
                ps.append(p)
        return ps

    def short(t,ps,b,a):
        # Only the single prime a comes from the opposite member.
        small,large = [],[]
        for q in ps:
            if q==b or a*b*q>X:
                continue
            e = t//(b*q)
            if b*q<e:
                small.append(q)
            if b<q<e<b*q:
                large.append(q)
        up = sum(q>b for q in small)
        D = up==len(small)==1
        F = up==len(small)>=2
        B = a**3<=X and bool(large) and not small
        rec = count = 0
        for q in large:
            hit = q*X<a*t
            rec += max(0,2*(b*X<a*t)+2*hit-3*(hit and a*q*q>X))
            count += b*X<a*t and a<=q
        hit_pairs = sum(b<q and b*q*X<a*t for q in small)
        mark = b*X<a*t and a*b*b>X
        return up,D,B,F,rec,count,hit_pairs,mark,bool(small)

    # The two lists carry the same key and different input columns.
    left, right = [],[]
    groups = defaultdict(Counter)
    totals = Counter()
    for n in range(2,x+1):
        ps,qs = trials(n),trials(n+2)
        if ps is not None and qs is not None:
            for m,t,P,T in ((n,n+2,ps,qs),(n+2,n,qs,ps)):
                totals['D']+=2*(len(T)==2)
                for b in T:
                    cell = (m<t,b,t//b//width)
                    g = groups[cell]
                    g['top']+=len(T)==3 and b!=T[0]
                    for a in P:
                        left.append(((cell,a),m,P))
                        right.append(((cell,a),t,T))
        if n not in (x//2,x):
            continue
        r = totals.copy()
        first = {}
        for (cell,a),m,P in left:
            assert (cell,a) not in first
            first[cell,a] = short(m,P,a,cell[1])[:4]
        for (cell,a),t,T in reversed(right):
            b = cell[1]
            up,_,B,F = first.pop((cell,a))
            _,otherD,otherB,otherF,R,C,H,W,small = short(t,T,b,a)
            r['D']+=2*otherD*(up-1+3*B+3*F)
            r['F']+=18*F*otherF
            r['B']+=6*(B+3*F)*otherB
            r['J']+=2*H*otherD
            r['R']+=R*small
            r['witnesses']+=C*small
            g = groups[cell]
            g['protected']+=W and small
            g['marks']+=W
        assert not first
        for g in groups.values():
            r['enhanced']+=3*max(g['protected'],g['marks']-2*g['top'])
            g['marks']=g['protected']=0
        for k in ('D','F','B','J','R','witnesses','enhanced'):
            assert r[k]==records[x,n][k], (x,n,k,r[k],records[x,n][k])
    print("Matched independent passes at",x)


def check():
    prev = {(r['x'],r['end'],r['width']):r for r in data('companion_counts.csv')}
    records = {}
    for r in data('adjacent_recovery.csv'):
        x,n = r['x'],r['end']
        assert (x,n) not in records
        records[x,n] = r
        q = prev[x,n,r['width']]
        assert r['N']==q['N'] and r['old']==q['base']-q['H']
        assert r['Rlo']==q['recovery_lo'] and r['R']==q['false_recovery']
        assert r['J']==q['unmatched']
        assert r['B']+r['D']+r['F']==3*q['N']-q['base']+q['U']
        assert r['gain']==q['empty']+q['blocked_lo']
        assert r['gain']<=r['enhanced']<=q['unnecessary']
        assert r['Blo']<=r['B']<=r['Blo']+18*r['Bmix']
        assert 2*r['witnesses']<=r['R']
        assert r['Rlo']<=r['R']<=r['Rlo']+48*r['Rmix']
        assert r['score']==r['old']+r['enhanced']+r['R']+r['J']+r['B']+r['D']+r['F']
        assert q['restored']<=r['score']<=3*r['N']
        assert 3*r['N']-r['score']==q['unnecessary']-r['enhanced']
    assert set(records)=={(x,n) for x,n,_ in prev}
    for x in (10000,100000,1000000):
        finite(x,records)
    assert (records[10**9,10**9]['score']+2)//3==3246338
    print("Checked all",len(records),"samples")


if __name__=="__main__":
    constant()
    check()
