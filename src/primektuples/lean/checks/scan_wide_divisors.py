"""Enumerate the two orientations by c,d,e. All interval comparisons are integral."""
from bisect import bisect_right
from collections import Counter
import csv
import sys

from scan_absent_divisors import eligible_odd, power_limit

FIELDS = ('eligible', 'room', 'absent', 'absent_room', 'prime_e_absent',
          'safe', 'exception', 'credit', 'first_exception_t', 'first_exception_m')


def factors(m, primes):
    # m is already known to be squarefree and rough.
    fac = []
    for p in primes:
        if p*p > m:
            break
        if m % p == 0:
            fac.append(p)
            m //= p
    if m > 1:
        fac.append(m)
    return fac


def scan(x):
    X = x+2
    u, low, high = (power_limit(X, a, b) for a, b in ((1, 5), (2, 5), (7, 15)))
    good, primes = eligible_odd(X, u)
    prime_set = set(primes)
    es = [e for e in range(low+1, high+1) if e % 2 and good[e//2]]
    r = Counter()
    for c in primes:
        if c*c*(low+1) > X:
            break
        for d in primes:
            k = c*d
            if k*(low+1) > X:
                break
            if c >= d:
                continue
            for e in es[bisect_right(es, d):bisect_right(es, min(k-1, X//k))]:
                t = k*e
                if not good[t//2]:
                    continue
                for m in (t-2, t+2):
                    if m > X or not good[m//2]:
                        continue
                    r['eligible'] += 1
                    first = max(low, X//k)+1
                    room = first*first < m
                    r['room'] += int(room)
                    if room:
                        ps = factors(m, primes)
                        divs = [1]
                        for p in ps:
                            divs += [a*p for a in divs]
                        if any(a >= first and a*a < m for a in divs):
                            continue
                    else:
                        ps = factors(m, primes)
                    r['absent'] += 1
                    r['absent_room'] += int(room)
                    triple = e in prime_set
                    r['prime_e_absent'] += int(triple)
                    safe = not triple or d**3*m*m <= X**3
                    r['safe'] += int(safe)
                    exceptional = (triple and len(ps) == 3 and ps[-1]**2 < m
                                   and d*ps[0]*ps[1] > X)
                    if exceptional:
                        assert not safe and c*ps[0]*ps[1] <= X < e*ps[0]*ps[1]
                        if not r['exception']:
                            r['first_exception_t'] = t
                            r['first_exception_m'] = m
                        r['exception'] += 1
                    r['credit'] += int(not exceptional)
    assert r['safe'] <= r['credit'] <= r['absent'] <= r['eligible']
    assert r['absent']-r['credit'] == r['exception']
    return [x, u, *(r[key] for key in FIELDS)]


if __name__ == '__main__':
    out = csv.writer(sys.stdout, lineterminator='\n')
    out.writerow(['x', 'u', *FIELDS])
    for n in (10**4, 10**5, 10**6, 10**7, 10**8):
        out.writerow(scan(n))
