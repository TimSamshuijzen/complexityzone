"""Exact weight checks and explicit phase tests for RELATIVE_PHASE.md."""
from fractions import Fraction as Q
from itertools import product
from math import gcd, prod, sqrt

from test_forced_prime import unit_characters
from test_gauss_pair import close, root


def divisors(n):
    return [k for k in range(1, n+1) if n % k == 0]


def delta():
    # The divisor identity needs only evenness and the values at zero.
    def w(x):
        return max(0, 1-abs(abs(x)-1))

    def v(x):
        return max(0, 1-abs(x)/2)

    for size in (3, 5, 11):
        mass = sum(w(Q(l, size)) for l in range(1, 2*size+1))
        for n in range(-95, 96):
            lhs = rhs = 0
            for l in range(1, 2*size+1):
                x, y = Q(l, size), Q(n, l*size)
                weight = w(x)*v(y)-v(x)*w(y)
                if n % l == 0:
                    lhs += weight
                # Reduce the additive characters to complete unit sums.
                for d in divisors(l):
                    ram = sum(root(d, a*n) for a in range(d) if gcd(a, d) == 1)
                    rhs += float(weight/l)*ram
            assert lhs == mass*(n == 0)
            close(rhs, float(lhs))
    print('Divisor switch and reduced fractions checked on 573 signed differences.')


def shifted_transform():
    # Finite Fourier inversion in place of the real integral in (7).
    # All tested differences have absolute value < period/2.
    size, period = 5, 163
    left = [9, 15, 21, 21, 25, 33, 39, 49, 51, 65, 77]
    right = [11, 17, 22, 23, 35, 44, 49, 51, 67, 87]
    assert max(abs(m+2-t) for m in left for t in right) < period/2

    def w(x):
        return max(0, 1-abs(abs(x)-1))

    def v(x):
        return max(0, 1-abs(x)/2)

    mass = sum(w(l/size) for l in range(1, 2*size+1))
    spectra = {}
    for l in range(1, 2*size+1):
        x = l/size
        samples = []
        for n in range(-(period//2), period//2+1):
            y = n/(l*size)
            samples.append((n, (w(x)*v(y)-v(x)*w(y))/(l*mass)))
        spectra[l] = [sum(z*root(period, -n*j) for n, z in samples)/period
                      for j in range(period)]
    answer = 0j
    for d in range(1, 2*size+1):
        for j in range(period):
            weight = sum(spectra[l][j] for l in range(d, 2*size+1, d))
            for a in range(d):
                if gcd(a, d) != 1:
                    continue

                def phase(m):
                    return root(d, a*m)*root(period, j*m)

                answer += (weight*phase(2)*sum(phase(m) for m in left)*
                           sum(phase(t) for t in right).conjugate())
    direct = sum(m+2 == t for m in left for t in right)
    assert direct != sum(m-2 == t for m in left for t in right)
    close(answer, direct)
    print(f'Weighted Fourier sum recovers all {direct} pairs at shift two.')


def orbit():
    # Brute force over all restrictions of global characters. Every
    # character of H occurs, possibly more than once.
    for d in range(1, 56):
        chars = unit_characters(d)
        units = list(chars[0])
        for b in divisors(d):
            m = d//b
            h = [t for t in units if (t-1) % b == 0]
            g = gcd(b, m)
            assert len({2*t % m for t in h})*2*g >= len(h)
            for chi in chars:
                vals = [sum(chi[t]*root(d, v*t) for t in h) for v in range(m)]
                close(sum(abs(z)**2 for z in vals), m*len(h))
                assert max(abs(vals[2*a % m])**2 for a in units) <= 2*g*m+1e-8
                if all(abs(chi[t]-1) < 1e-8 for t in h):
                    assert max(abs(vals[2*a % m]) for a in units) <= 3+1e-8
    # At d=9 the twisted average can still have modulus one.
    close(max(abs(sum(c[t]*root(9, 2*t) for t in (1, 4, 7))) for c in unit_characters(9)), 3)
    print('Short-grid Parseval and orbit bounds checked through modulus 55.')


def primitive_rectangle():
    p, q = 5, 43
    d = p*q
    chars_p, chars_q = unit_characters(p), unit_characters(q)
    local = next(c for c in chars_p if abs(c[2]**2+1) < 1e-8)
    free = [c for c in chars_q if any(abs(z-1) > 1e-8 for z in c.values())]
    units = [a for a in range(d) if gcd(a, d) == 1]
    h = [a for a in units if a % q == 1]
    left = [{a: local[a % p]*c[a % q] for a in units} for c in free[:20]]
    right = [{a: local[a % p].conjugate()*c[a % q] for a in units} for c in free[20:]]
    assert (len(left), len(right)) == (20, 21)
    n = len(units)

    def primitive(c):
        return all(any(abs(c[a]-1) > 1e-8 for a in units if a % b == 1) for b in (p, q))

    def entry(x, y):
        return sum(root(d, 2*a)*x[a]*y[a].conjugate() for a in units)/n

    assert all(primitive(c) for c in left+right)
    for x, y in product(left, right):
        assert primitive({a: x[a]*y[a].conjugate() for a in units})
        assert all(abs(x[t]*y[t]-1) < 1e-8 for t in h)
        close(abs(entry(x, y)), sqrt(d)/n)
    absolute_norm = sqrt(len(left)*len(right)*d)/n
    bound = sqrt(p)/(p-1)
    assert absolute_norm > 1.78 and bound < .56

    def project(rows, chars):
        values = [prod(r) for r in rows]
        signal = {a: sum(root(d, a*w)*root(100003, w) for w in values) for a in units}
        coeff = [sum(signal[a]*c[a].conjugate() for a in units)/n for c in chars]
        return {a: sum(z*c[a] for z, c in zip(coeff, chars)) for a in units}

    f = project(product((3, 7), (11, 13), (17, 19), (1, 2), (23, 29)), left)
    t = project(product((7, 11), (13, 17), (19, 23), (29, 31)), right)
    avg = {a: sum(local[j % p]**2*root(d, 2*a*j) for j in h)/len(h) for a in units}
    assert all(abs(abs(z)-bound) < 1e-8 for z in avg.values())
    close(entry(f, t), sum(avg[a]*f[a]*t[a].conjugate() for a in units)/n)
    energy = sqrt(sum(abs(z)**2 for z in f.values())*sum(abs(z)**2 for z in t.values()))/n
    ratio = abs(entry(f, t))/energy
    assert 0 < ratio <= bound+1e-8
    print(f'Primitive rectangle at 215: absolute norm {absolute_norm:.6f}, '
          f'phase bound {bound:.6f}, sample ratio {ratio:.6f}.')


def endpoints():
    pos = lambda x: max(x, 0)
    slope = Q('.513')/Q('.093')
    assert Q(2, 3)*slope > 1 and 2*slope > 1
    # In the positive part the right side minus u increases with u
    # and decreases with k. Only the two upper corners are needed.
    for u, k, c in ((Q('.465'), 0, Q('.094')), (Q('.5'), Q('.02'), Q('.11'))):
        assert u+Q('.5')-2*k <= Q('.975')
        assert Q(5, 3)*c+Q(2, 3)*(slope*(u-Q('.382')-2*k)+k) < u
    assert 3*Q('.1929') > Q('.55')
    assert Q('.5')-Q('.488') >= Q('.012')
    assert 2*(Q('.488')-Q('.312'))+Q('.094') < Q('.488')
    # The affine and positive-part bounds are convex on each rectangle.
    for u in map(Q, ('.465', '.5')):
        for h in map(Q, ('.057', '.31')):
            assert 5*pos(u-Q('.312')-2*h)+h+Q('.065') < u
        for h in map(Q, ('.073', '.2')):
            assert 4*Q('.0281')+5*pos(u-Q('.312')-2*h)+h+Q('.065') < u
        assert Q(3, 2)*Q('.0281')+Q('.31')+Q('.065') < u
    assert 2*Q('.1929') > 1-2*Q('.31')
    assert Q('.394') > 1-2*Q('.31')
    assert 1-2*(Q('.1929')+Q('.2')+Q(11, 150)) < Q('.1929')
    print('Balanced-weight denominator and conductor thresholds verified.')


if __name__ == '__main__':
    delta()
    shifted_transform()
    orbit()
    primitive_rectangle()
    endpoints()
