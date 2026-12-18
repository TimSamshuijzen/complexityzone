"""Rational exponent certificates and finite tests for GAUSS_PAIR.md."""
from cmath import exp
from fractions import Fraction as Q
from itertools import product
from math import gcd, pi, prod, sqrt

from test_forced_prime import unit_characters


def exponents():
    v, gamma = Q('.445'), Q(24, 13)
    # Check every subset of marked primes in the four disjoint intervals.
    low = [Q(x) for x in ('.205', '.230', '.250', '.294')]
    for mask in product([False, True], repeat=4):
        g = sum(x for x, flag in zip(low, mask) if flag)
        if g > v:
            continue
        remaining = sorted(x for x, flag in zip(low, mask) if not flag)
        need = 2*v-2*g
        if sum(mask) == 0:
            powers = (2, 4, 3)
            assert 2*(low[0]+low[2]) >= need and 4*low[1] >= need
            assert 3*low[3] == Q('.882')
            assert gamma/(2*3) == Q(4, 13)
        else:
            assert sum(mask) <= 2
            powers = (3, 3, 2) if sum(mask) == 1 else (1, 1)
            assert all(x*n >= need for x, n in zip(remaining, powers))
        assert Q(13, 12) <= sum(Q(1, n) for n in powers) <= 2
    assert 3*Q('.1929') > Q('.1')+v
    # The losses are convex, so checking the vertices suffices.
    pos = lambda x: max(x, 0)
    for u in (Q(0), Q('.1'), Q('.437'), v):
        loss = Q(4, 13)*pos(u+v-Q('.882'))
        assert loss-(2-gamma)*u/27 <= -u/6500
        assert loss+(gamma-1)*u/27 <= Q('.037')*u
        if u >= Q('.1'):
            for m in (Q('.404'), Q('.406')):
                losses = sum(pos(w-h) for h in (m, 1-m) for w in (v, u+v))
                assert losses <= Q('1.845')*u
                assert -u/2+Q('.037')*u+losses/4 <= -u/600
    xi = Q(1, 26000)
    assert (Q(1, 6500)-xi)/2 >= Q(1, 20000)
    assert Q(1, 600)-xi >= Q(1, 20000)
    assert 1-v == Q('.555') and v < Q('.48')
    # Larger f boxes. Test the loss at the largest allowed theta.
    assert 2*Q('.455') == 2*(low[0]+low[2]) == 3*Q(91,300)
    assert 2*Q('.455')-2*low[0] <= Q('.500')
    assert 2*Q('.455')-2*(low[0]+low[1]) <= Q('.040')
    assert Q('.455')+Q('.11') < 3*Q('.1929')
    for u in (Q('.11'), Q('.455')):
        loss = max(u+Q('.102'), 2*u-Q('.039'))
        assert -u/2+u/80+loss/4 <= -u/200
    print('All endpoint inequalities and marked prime subsets verified.')


def root(d, h):
    return exp(2j*pi*(h % d)/d)


def close(x, y):
    assert abs(x-y) < 1e-8*(1+abs(y)), (x, y)


def pairing():
    # The matrix is normalized by phi(d). All characters are included,
    # even those induced from proper divisors.
    for d in (1, 2, 4, 6, 8, 9, 12, 15, 16, 21, 25, 30, 35, 40, 45, 59, 60):
        chars = unit_characters(d)
        units = list(chars[0])
        phi = len(units)

        def entry(x, y):
            return sum(root(d, 2*a)*x[a]*y[a].conjugate() for a in units)

        matrix = [[entry(x, y) for y in chars] for x in chars]
        for i, row in enumerate(matrix):
            assert max(map(abs, row)) <= sqrt(d*gcd(d, 2))+1e-8
            for j, other in enumerate(matrix):
                close(sum(x*y.conjugate() for x, y in zip(row, other)),
                      phi*phi if i == j else 0)

        def synth(c):
            return {a: sum(z*x[a] for z, x in zip(c, chars)) for a in units}
        left = [complex(i % 4, 1)/(1+i) for i in range(phi)]
        right = [complex(1, i % 3)/(2+i) for i in range(phi)]
        close(entry(synth(left), synth(right)),
              sum(x*y.conjugate()*matrix[i][j] for i, x in enumerate(left)
                  for j, y in enumerate(right)))
        small = [y if abs(y) <= .25 else 0 for y in right]
        close(sum(abs(z)**2 for z in synth(small).values()),
              phi*sum(abs(z)**2 for z in small))

    # Termwise absolute values would lose a factor sqrt(d) on this example.
    d = 59
    chars = unit_characters(d)
    row = [sum(root(d, 2*a)*y[a].conjugate() for a in y) for y in chars]
    close(sum(row), (d-1)*root(d, 2))
    assert sum(map(abs, row)) > 7*abs(sum(row))
    print('Fixed shift, unitary pairing, projection and cancellation verified.')


def signed_packet():
    # Finite products. The primes are distinct within each tuple so that
    # their marked factors give exactly gcd(product, d).
    left = [prod(row) for row in product((3, 5), (11, 13), (17, 19))]
    right = [prod(row) for row in product((2, 7), (23, 29), (31, 37))]
    beta = 1/100003
    for d in (6, 9, 12, 14, 21, 25, 30, 35, 44, 49, 51, 55, 60, 65, 77):
        units = [a for a in range(d) if gcd(a, d) == 1]

        def expand(values):
            pieces = []
            for g in {gcd(n, d) for n in values}:
                k = d//g
                chars = unit_characters(k)
                for chi in chars:
                    gauss = sum(root(k, a)*chi[a].conjugate() for a in chi)
                    b = sum(exp(2j*pi*beta*n)*chi[(n//g) % k]
                            for n in values if gcd(n, d) == g)
                    pieces.append((b*gauss/len(chars), {a: chi[a % k] for a in units}))
            direct = {a: sum(root(d, a*n)*exp(2j*pi*beta*n) for n in values)
                      for a in units}
            for a in units:
                close(sum(c*x[a] for c, x in pieces), direct[a])
            return direct, pieces

        f, xs = expand(left)
        t, ys = expand(right)
        paired = sum(x*y.conjugate()*sum(root(d, 2*a)*c[a]*e[a].conjugate()
                                        for a in units)
                     for x, c in xs for y, e in ys)
        close(paired, sum(root(d, 2*a)*f[a]*t[a].conjugate() for a in units))
    print('Nonunit products and both lifted character expansions verified.')


if __name__ == '__main__':
    exponents()
    pairing()
    signed_packet()
