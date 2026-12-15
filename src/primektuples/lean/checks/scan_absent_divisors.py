"""Count the k bands and check the divisor switch. Output CSV to stdout."""
from bisect import bisect_right
from collections import Counter
import csv
from math import gcd, isqrt
import sys


def eligible_odd(X, u):
    """Table indexed by n//2 for odd 1 < n <= X."""
    good = bytearray(b'\x01')*((X+1)//2)
    good[0] = 0
    primes = []
    for p in range(3, isqrt(X)+1, 2):
        if any(p % q == 0 for q in primes if q*q <= p):
            continue
        primes.append(p)
        d = p if p <= u else p*p
        start = d//2
        good[start::d] = bytes((len(good)-start+d-1)//d)
    return good, [p for p in primes if p > u]


def power_limit(X, n, d):
    k = int(X**(n/d))
    assert k**d <= X**n < (k+1)**d
    return k


def scan(x):
    X = x+2
    u = power_limit(X, 1, 5)
    root = isqrt(X)
    good, primes = eligible_odd(X, u)
    candidates = [i for i in range(3, root+1, 2) if good[i//2]]
    bands = {'narrow': power_limit(X, 50097, 100000),
             'double': isqrt(4*X)}
    totals = {name: Counter() for name in bands}
    for c in primes:
        if c*c >= 2*root+2:
            break
        for d in primes:
            k = c*d
            if k > bands['double']:
                break
            if c >= d or k <= root:
                continue
            assert k**5 <= X**3
            lo = X//k
            first = lo+1
            es = candidates[bisect_right(candidates, d):bisect_right(candidates, lo)]
            for eps in (2, -2):
                counts = Counter()
                # For each a there is at most one b in (a,k).
                for a in candidates[bisect_right(candidates, lo):]:
                    if gcd(a, k) != 1:
                        continue
                    b = -eps*pow(a, -1, k) % k
                    if not a < b or b % 2 == 0:
                        continue
                    m = a*b
                    if m <= X and 2 <= m+eps <= X and good[m//2] and good[(m+eps)//2]:
                        e = (m+eps)//k
                        if e > d:
                            assert a**5 > X**2 and a*k > X and e < k
                            counts[e] += 1
                row = Counter()
                for e in es:
                    t = k*e
                    m = t-eps
                    if not (2 <= m <= X and good[t//2] and good[m//2]):
                        continue
                    size = counts.pop(e, 0)
                    assert e < k
                    if x <= 10**6:
                        direct = sum(1 for a in range(first, isqrt(m-1)+1) if m % a == 0)
                        assert size == direct
                    row['eligible'] += 1
                    row['room'] += int(first*first < m)
                    row['hits'] += size
                    row['extra'] += max(size-1, 0)
                    row['absent'] += int(size == 0)
                    row['room_absent'] += int(first*first < m and not size)
                assert not counts
                for name, top in bands.items():
                    if k <= top:
                        totals[name].update(row)
    for name, r in totals.items():
        assert r['eligible']+r['extra'] == r['hits']+r['absent']
        assert r['room']+r['extra'] == r['hits']+r['room_absent']
        yield [x, u, name, bands[name], *(r[key] for key in FIELDS)]


FIELDS = ['eligible', 'room', 'hits', 'extra', 'absent', 'room_absent']
if __name__ == '__main__':
    out = csv.writer(sys.stdout, lineterminator='\n')
    out.writerow(['x', 'u', 'band', 'k_max', *FIELDS])
    for n in (10**5, 10**6, 10**7, 10**8):
        out.writerows(scan(n))
