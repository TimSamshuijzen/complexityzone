"""Independent finite checks and outward sums for EMPTY_GROUPS.md."""
from collections import Counter, defaultdict
from itertools import combinations
from math import isqrt

from test_companion_counts import data, windows
from test_ordered_trials import Q, masses, up, log_bound


def constants(steps=8000):
    B,F = masses(steps)
    D = 0
    dz = Q(1,10*steps)
    for k in range(steps):
        l = Q(2,5)+k*dz
        D += dz*up(log_bound(5*(l+dz)-1)/(l*(1-l)))
    log3 = log_bound(Q(2))+log_bound(Q(3,2))
    old = 12*log3 + Q(20,3)*(Q(7,2)*D+12*B+63*F)
    bounds = (40*B, Q(20,3)*(2*D+48*F), Q(20,3)*(2*D+6*B+48*F), old)
    assert all(v<Q(limit,1000) for v,limit in zip(bounds,(12758,5927,18685,46986)))
    print("Upper sums for retained marks, residual, joint loss, old loss", *(up(v) for v in bounds))


def enumerate_window(x, records):
    X = x+2
    v = 2
    while v**5<=X:
        v += 1
    least = list(range(X+1))
    for p in range(2,isqrt(X)+1):
        if least[p]==p:
            for n in range(p*p,X+1,p):
                least[n] = min(least[n],p)

    def trials(m):
        factors = set()
        k = m
        while k>1:
            p = least[k]
            if p<v or p in factors:
                return None
            factors.add(p)
            k //= p
        return sorted(p for p in factors if p*p<m)

    # Rebuild the per-row diagnostics independently. Use just the two
    # column totals for each lower and upper estimate below.
    cells = defaultdict(Counter)
    totals = Counter()

    def orient(m,t,ps,qs):
        i,j = len(ps),len(qs)
        side = m<t
        paired = {t//(p*q):p for p,q in combinations(qs,2)}
        recover = Counter()
        for p,q in combinations(qs,2):
            e = t//(p*q)
            if not q<e<p*q:
                continue
            for a in ps:
                if a*p*q<=X:
                    h = 2*(p*X<a*t)+2*(q*X<a*t)
                    recover[p] += max(0,h-3*(q*X<a*t and a*q*q>X))
        for b in qs+[p*q for p,q in combinations(qs,2) if (p*q)**2<t]:
            prime = b in qs
            top = prime and b in paired and paired[b]<b
            count = sum(b*X<a*t for a in ps)
            w = sum(b*X<a*t and a*b*b>X for a in ps) if prime else 0
            assert w<=2
            totals["unnecessary"] += 3*w*(not top)
            if not prime and b not in paired:
                totals["unmatched"] += 2*count
            if j==4:
                totals["false_recovery"] += recover[b]
            # Here the trial counts give an independent way to check
            # the signed formula and the split and fourth-factor sums.
            s = (i==3)+3*(i==4)
            first = b==qs[0]
            for D in windows(x):
                c = cells[D,side,b,t//b//D]
                c.update(n=1, top=int(top), w=w, g=int(b in paired), a=count,
                         R=recover[b], four=int(j==4), D=int(first and j==2),
                         B=int(first and j==3), F=int(first and j==4),
                         d=(s+(i==0))*(b**4<=X), s=s*(b**3<=X),
                         f=(i==4)*(b**4<=X))

    for n in range(2,x+1):
        ps,qs = trials(n),trials(n+2)
        if ps is not None and qs is not None:
            before = totals.copy()
            orient(n,n+2,ps,qs)
            orient(n+2,n,qs,ps)
            delta = totals-before
            i,j = len(ps),len(qs)
            # Directly check the budgets in (9) and (10) at each start.
            loss = ((0,0,2,0,0), (0,0,0,0,0), (2,0,0,2,6),
                    (0,0,2,12,18), (0,0,6,18,36))[i][j]
            V = delta['unmatched']+delta['false_recovery']
            H = sum(len(p)==1 and p[0]**4>X for p in (ps,qs))
            d,b,f = ((i==k)+(j==k) for k in (2,3,4))
            assert V<=2*d+48*f
            assert loss+V<=2*d+6*b+48*f
            assert 2*(loss+V+delta['unnecessary'])<=3*H+7*d+24*b+126*f
        if n not in (x//2,x):
            continue
        sums = {D:totals.copy() for D in windows(x)}
        for (D,_,b,_),c in cells.items():
            r = sums[D]
            N,T,W = c['n'],c['top'],c['w']
            r['mixed_pairs'] += T*(N-T)
            if not T:
                r['empty'] += 3*W
            else:
                r['blocked_cap'] += 3*min(W,2*(N-T))
                r['blocked_lo'] += 3*max(0,W-2*T)
            for name,w,g,cap,scale in (
                    ('prime','a','g',4,2*(least[b]==b)),
                    ('recovery','R','four',48,1),
                    ('credit','d','D',3,2),
                    ('credit','s','B',3,6),
                    ('credit','f','F',1,18)):
                r[name+'_lo'] += scale*max(0,c[w]-cap*(N-c[g]))
                r[name+'_hi'] += scale*min(c[w],cap*c[g])
        for D,r in sums.items():
            ref = records[x,n,D]
            for k,val in r.items():
                assert ref[k]==val, (x,n,D,k,ref[k],val)
    print("Independent columns agree at",x)


def check():
    old = {(r['x'],r['end']):r for r in data('ordered_trials.csv')}
    records = {}
    for r in data('companion_counts.csv'):
        x,n,D = r['x'],r['end'],r['width']
        assert (x,n,D) not in records
        records[x,n,D] = r
        q = old[x,n]
        V = r['unmatched']+r['false_recovery']
        L = r['unnecessary']-r['empty']
        assert q['short']+r['empty']+L+V==q['K']
        assert r['semi']-r['exposed']<=r['empty']<=q['marks']-r['kept']
        assert r['blocked_lo']<=L<=r['blocked_cap']<=6*r['mixed_pairs']<=6*r['collisions']
        assert r['unmatched_lo']==q['composite']-(r['upper']-r['prime_hi'])
        assert 0<=r['unmatched_lo']<=r['unmatched']<=q['composite']-(r['lower']-r['prime_lo'])
        assert r['recovery_lo']<=r['false_recovery']<=r['recovery_hi']
        assert r['credit_lo']<=3*r['N']-q['K']<=r['credit_hi']
        assert q['marks']-r['unnecessary']<=6*q['B']
        assert r['gain_floor']==q['marks']+q['recovery']-r['prime_hi']-r['recovery_hi']-r['blocked_cap']
        assert r['gain_floor']<=r['empty']<=q['marks']+q['recovery']-r['prime_lo']-r['recovery_lo']-r['blocked_lo']
        assert r['restored']==q['short']+r['empty']+r['blocked_lo']+r['unmatched_lo']+r['recovery_lo']+r['credit_lo']
        target = 3*r['N']
        assert 0<=target-r['restored']<=104*r['collisions']
        direct_lo = r['base']-r['upper']+r['credit_lo']
        direct_hi = r['base']-r['lower']+r['credit_hi']
        assert direct_lo<=target<=direct_hi<=direct_lo+50*r['collisions']
    assert set(records)=={(x,n,D) for x,n in old for D in windows(x)}
    for x in (10000,100000,1000000):
        enumerate_window(x,records)
    big = records[10**9,10**9,21]
    assert (big["restored"]+2)//3==3002194
    assert big["empty"]==5770578 and big["gain_floor"]==4010063
    print("Checked all",len(records),"joint estimates")


if __name__=="__main__":
    constants()
    check()
