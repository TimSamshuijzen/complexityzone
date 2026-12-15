"""Independent check of the switch. Run python3 -B test_switched_semiprimes.py."""
import csv
from math import gcd, isqrt
from pathlib import Path


def check_small(x, u):
    X = x + 2
    # Sieve by trial division, independently of the odd-only C++ factor table.
    least = list(range(X+1))
    count = [0]*(X+1)
    squarefree = bytearray(b'\1')*(X+1)
    for p in range(2, X+1):
        if least[p] == p:
            for n in range(p, X+1, p):
                least[n] = min(least[n], p)
                count[n] += 1
            for n in range(p*p, X+1, p*p):
                squarefree[n] = 0

    def good(n):
        return least[n] > u and squarefree[n]

    mixed = 0
    A, B = (0, 0, 1, 3, 7), (0, 0, 0, 1, 6)
    for n in range(2, x+1):
        if good(n) and good(n+2):
            l, r = count[n], count[n+2]
            mixed += A[l]*B[r] + B[l]*A[r]

    out = dict.fromkeys(('unfiltered', 'level', 'full', 'plus', 'edge',
                         'near', 'balanced', 'corner'), 0)
    out['mixed'] = mixed
    # Walk the *switched* variables. The two signs are distinct.
    for e in range(isqrt(isqrt(X))+1, isqrt(X)+1):
        if not good(e):
            continue
        for b in range(e+1, (X-1)//e+1):
            if b % 2 == 0 or gcd(e, b) != 1:
                continue
            inv = pow(e, -1, b)
            for gap in (2, -2):
                start = isqrt(X)+1
                start += (gap*inv-start) % b
                for k in range(start, min(e*e-1, X//e)+1, b):
                    a = (k*e-gap)//b
                    if a >= b or a*b > X or a*k <= X or not good(a) or not good(k*e):
                        continue
                    p = least[k]
                    if not p*p < k < p*e:
                        continue
                    assert least[k//p] == k//p and a*b+gap == k*e
                    out['unfiltered'] += 1
                    out['level'] += int(a*least[b] > isqrt(X))
                    if good(a*b):
                        out['full'] += 1
                        out['plus'] += int(gap == 2)
                        out['edge'] += int(2*b*e >= X)
                        out['near'] += int(a*k <= 2*X)
                        out['balanced'] += int(4*a*a >= X)
                        out['corner'] += int(a**3 <= 8*X)
    return out


def certify(steps=2000):
    """Upper Riemann sum for the two-dimensional integral, with outward rounding."""
    from fractions import Fraction as Q
    scale = 10**12

    def up(t):
        return Q(-((-t.numerator * scale) // t.denominator), scale)

    dz = Q(1, 15*steps)
    inner = outer = 0
    for i in range(1, steps+1):
        a = Q(1, 3) + i*dz
        # Upper bound for log(a/(1-2a)) = 2 atanh(r).
        r = (3*a-1)/(1-a)
        assert 0 < r <= Q(1, 3)
        log_upper = 2*sum(r**(2*j+1)/(2*j+1) for j in range(6))
        log_upper += 2*r**13/(13*(1-r*r))
        z0 = a-dz
        inner += dz*up(log_upper/(z0*(1-z0)))
        outer += dz*up(2*inner/(a*(Q(1, 2)-a)))
    assert outer < Q(93, 1000)
    return up(outer)


if __name__ == '__main__':
    with Path(__file__).with_name('switched_semiprimes.csv').open() as f:
        rows = list(csv.DictReader(f))
    assert [int(r['x']) for r in rows] == [s*10**j for j in range(4, 9)
                                           for s in (1, 2, 5) if s*10**j <= 10**8]
    checked = 0
    for row in rows:
        x, u = int(row['x']), int(row['u'])
        assert u**5 <= x+2 < (u+1)**5
        full = int(row['full'])
        assert full <= int(row['level']) <= int(row['unfiltered'])
        assert full <= int(row['mixed'])
        assert 0 <= int(row['edge']) <= int(row['near']) <= full
        if x <= 10**6:
            for key, value in check_small(x, u).items():
                assert value == int(row[key]), (x, key, value, row[key])
            checked += 1
    print(f'{len(rows)} rows checked, {checked} independent progression counts through 10^6.')
    print('Upper bound per sign in units of S X/(log X)^2:', certify())
