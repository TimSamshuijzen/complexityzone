"""Independent short-product reconstruction and checks for COMPANION_COUNTS.md."""
import csv
from collections import defaultdict
from itertools import combinations
from math import ceil, isqrt, log
from pathlib import Path


def data(name):
    with Path(__file__).with_name(name).open() as fo:
        for record in csv.DictReader(fo):
            yield {k: int(v) for k,v in record.items()}


def windows(x):
    X = x+2
    L = log(X)
    d = ceil(L**1.5)
    return (ceil(L), d, 8*d, 64*d)


def enumerate_short(x, records):
    """No joint row test of an a from m and a long pair on t."""
    X = x+2
    u = 1
    while (u+1)**5 <= X:
        u += 1
    least = list(range(X+1))
    for p in range(2, isqrt(X)+1):
        if least[p] == p:
            for n in range(p*p, X+1, p):
                least[n] = min(least[n], p)

    def trials(n):
        if least[n] <= u:
            return None
        small = []
        v = n
        while v > 1:
            p = least[v]
            v //= p
            if v % p == 0:
                return None
            if p*p < n:
                small.append(p)
        return tuple(small)

    # The base sample is shared. In pass two only t and its orientation
    # are available. No neighboring trial list is used to form either gate.
    allowed = []
    left = defaultdict(lambda: [0,0,0])
    right = defaultdict(lambda: [0,0])
    mass = rest = 0

    def divisors(t, ps):
        return ps + tuple(p*q for p,q in combinations(ps,2) if (p*q)**2 < t)

    for n in range(2, x+1):
        mset, tset = trials(n), trials(n+2)
        if mset is None or tset is None:
            continue
        i,j = len(mset),len(tset)
        A,B = len(divisors(n,mset)),len(divisors(n+2,tset))
        mass += 3-2*(i+j)+i*(i-1)+j*(j-1)-A-B-A*B+2*(A*j+B*i)
        for side,t,ps,opp in ((0,n+2,tset,mset),(1,n,mset,tset)):
            allowed.append((side,t,ps))
            for b in divisors(t,ps):
                for D in windows(x):
                    left[side,D,b,t//b//D][0] += 1
                for a in opp:
                    assert a*b <= X
                    if b*X < a*t:
                        marked = b in ps and a*b*b > X
                        for D in windows(x):
                            s = left[side,D,b,t//b//D]
                            s[1] += 1
                            s[2] += marked
                        if b not in ps:
                            rest += 2
            # Only short c,d are used. The residual e has no prime test.
            for a in opp:
                for c,d in combinations(ps,2):
                    if a*c*d <= X:
                        mass -= 2
                        e = t//(c*d)
                        if d<e and e*e<t:
                            rest += max(0, 2*(c*X<a*t)+2*(d*X<a*t)
                                        -3*(d*X<a*t and a*d*d>X))
        if n in (x//2,x):
            right.clear()
            for side,t,ps in allowed:
                for p,q in combinations(ps,2):
                    assert p*q<=X
                    b = t//(p*q)
                    if 1<b and b*b<t:
                        for D in windows(x):
                            r = right[side,D,b,p*q//D]
                            r[0] += 1
                            r[1] += b in ps and p<b
            assert right.keys() <= left.keys()
            computed = {D: [0]*7 for D in windows(x)}
            for key, (N,A,W) in left.items():
                D = key[1]
                G,P = right.get(key,(0,0))
                assert 0<=P<=G<=N and 0<=W<=A<=4*N
                low = max(0,A-4*(N-G))
                high = min(A,4*G)
                assert low<=high<=low+4*G*(N-G)
                inc = (2*low,2*high,3*min(W,4*P),3*W,N*(N-1)//2,
                       int(G>0),int(0<G<N))
                for i,v in enumerate(inc):
                    computed[D][i] += v
            for D,(lo,hi,kept,old,coll,act,mix) in computed.items():
                r = records[x,n,D]
                assert (r['base'],r['lower'],r['upper']) == (mass,lo,hi)
                assert (r['kept'],r['filtered'],r['H']) == (kept,rest+kept,rest+old)
                assert (r['collisions'],r['active'],r['mixed']) == (coll,act,mix)
                assert r['score'] == mass-min(hi,rest+kept)
    print("Separate short sums agree at", x)


def check():
    older = {(r['x'],r['end']): r for r in data('ordered_trials.csv')}
    records = {}
    for r in data('companion_counts.csv'):
        x,n,D = r['x'],r['end'],r['width']
        assert (x,n,D) not in records
        records[x,n,D] = r
        prev = older[x,n]
        assert all(r[k] == prev[k] for k in ('N','U','H'))
        assert r['base'] == prev['K']+prev['U']
        assert r['semi']==prev['semi_marks']
        assert r['lower']<=r['U']<=r['upper']<=r['lower']+8*r['collisions']
        assert r['U']<=r['filtered']<=r['H']
        assert r['filtered']==r['H']-prev['marks']+r['kept']
        assert r['semi']-r['exposed']<=r['H']-r['filtered']
        assert r['score']==r['base']-min(r['filtered'],r['upper'])
        assert prev['short']<=r['score']<=prev['K']<=3*r['N']
    assert set(records) == {(x,n,D) for x,n in older for D in windows(x)}
    for x in (10000,100000,1000000):
        enumerate_short(x,records)
    r = records[10**9,10**9,21]
    assert 100*r['exposed'] < 9*r['semi']
    assert (r['score']+2)//3==1856820
    print("Checked",len(records),"samples and interval widths")


if __name__ == "__main__":
    check()
