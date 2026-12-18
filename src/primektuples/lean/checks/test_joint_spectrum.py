"""Exact rational checks for the common-denominator proof in JOINT_SPECTRUM.md."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import gcd, prod

from test_forced_prime import unit_characters
from test_gauss_pair import close, root


def positive(t):
    return max(0, t)


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def right_moments():
    cases = (
        ('.250', '.2535', [('0003', 5), ('0220', 12), ('1201', 8), ('2011', 16)], '.5125'),
        ('.2535', '.260', [('0003', 5), ('1030', 16), ('1201', 24), ('2002', 4)], '.5045'),
    )
    for lo, hi, words, expected in cases:
        row = [(tuple(map(int, word)), w) for word, w in words]
        assert [sum(w*(1-b[i]) for b, w in row) for i in range(4)] == [1, 1, 1, 2]
        maxima = []
        for p, q, j in product(map(Q, ('.205', '.206')), map(Q, ('.23', '.24')),
                               map(Q, (lo, hi))):
            lengths = (p, q, j, 1-p-q-j)
            assert min(dot(b, lengths) for b, _ in row) >= Q('.882')
            maxima.append(sum(w*positive(Q('.975')-dot(b, lengths)) for b, w in row))
            # The right square estimate and the mean of the single-prime bounds.
            assert sum(positive(Q('.5')-2*a) for a in lengths) <= Q('.13')
            assert sum(positive(Q('.5')-a) for a in lengths) == 1
            for mask in product((False, True), repeat=4):
                if not any(mask):
                    continue
                g = dot(mask, lengths)
                if g > Q('.5'):
                    continue
                free = sorted(a for a, mark in zip(lengths, mask) if not mark)
                powers = {3: (3, 3, 2), 2: (1, 1)}[len(free)]
                assert sum(Q(1, k) for k in powers) > 1
                assert min(k*a for k, a in zip(powers, free)) >= 1-2*g
        assert max(maxima) == Q(expected) < Q('.513')
        print(f'J in [{lo}, {hi}] -> maximum cost {max(maxima)}')


def left_moments():
    for a, b, e in product(map(Q, ('.201', '.202')), map(Q, ('.203', '.204')),
                           map(Q, ('.1929', '.2'))):
        c = 1-a-b-e
        assert 0 < a+b-c <= Q('.012')
        assert 0 < b-a <= Q('.003') and 0 < b-e <= Q('.0111')
        assert b-a+b-e+2*b-c <= Q('.0281')
        assert 4*b >= Q('.812') and 2*b >= Q('.406')
        for s in map(Q, ('0', str(Q(11, 150)), '.1929')):
            r = c-s
            assert Q('.2') < r < Q('.404')
            # No three of the four long primes can divide d.
            long = (a, b, e, r)
            assert min(map(sum, combinations(long, 3))) > Q('.5')
            assert min(long) > 1-2*Q('.407')
            assert sum(positive(Q('.5')-v) for v in (*long, s)) == Q('1.5')
    assert Q(11, 150) > Q('.073')
    # The unmarked and marked bounds on S+H are convex on each piece.
    for h in map(Q, ('.057', '.407')):
        assert 5*positive(Q('.188')-2*h)+h < Q('.435')
    for h in map(Q, ('.073', '.32', '.407')):
        k = 4 if h <= Q('.32') else 2
        # 5*x <= S+.0281 and S <= k*x + (1-k*B-2*H)^+.
        total = (k*Q('.0281') + 5*positive(1-k*Q('.203')-2*h))/(5-k)
        assert total+h < Q('.435')
    assert Q('.435')+Q('.065') == Q('.5')
    assert Q('.5')-Q('.057') == Q('.443')
    print('Left length exchanges, marks and center square bounds verified.')


def paired_ranges():
    theta = Q(39, 80)
    assert 2*theta == Q('.975')
    assert 3*Q('.1929') > theta+Q('.05')
    assert Q('.05') < Q(11, 150)
    assert theta < Q('.51') < Q('.596')
    assert Q('.5')-Q('.02') == Q('.48')
    assert 1-theta == Q(41, 80) and min(theta, Q('.48')) == 1-Q('.52')
    # m<u in both pieces, including the breakpoint of the fourth power.
    for u in (Q('.05'), Q('.812')-theta, theta):
        x = positive(u+theta-Q('.812'))
        assert min(5*x, 2*x+Q('.0815')) < u
    # In y>.882 the worst loss is at K=0, then u=theta.
    slope = Q('.513')/Q('.093')
    assert 1-2*slope < 0 and Q(2, 3)*slope-1 > 0
    bound = Q(5, 3)*Q('.0815')+Q(2, 3)*Q('.513')
    assert bound < theta
    # At u=.5 the sum T_0+x_f+K is convex on the allowed interval.
    for k in map(Q, ('.02', '.47')):
        assert 1-2*k <= Q('.975')
        assert slope*positive(1-2*k-Q('.882'))+k <= Q('.47')
    assert Q(5, 3)*Q('.11')+Q(2, 3)*Q('.47') == Q(149, 300) < Q('.5')
    assert 1-2*Q('.47') < Q('.882')
    print(f'Full cutoff {theta}, endpoint margin {theta-bound}, center bound 149/300.')


def conductor_projections():
    """Compare additive projection by fibers with the marked-prime expansion."""
    left = list(product((3, 5), (7, 11), (13, 17), (1, 2), (3, 7, 19)))
    right = list(product((2, 5), (3, 7), (11, 13), (17, 19)))
    for d in (6, 8, 9, 12, 15, 21, 25, 28, 30, 35, 44, 49, 60):
        units = [a for a in range(d) if gcd(a, d) == 1]
        divisors = [k for k in range(1, d+1) if d % k == 0]
        for rows in (left, right):
            grouped, removed = {}, []
            for row in rows:
                marks = [p for p in row if p > 1 and d % p == 0]
                w = prod(row)
                if len(set(marks)) < len(marks):
                    removed.append(w)
                    continue
                g = prod(marks)
                assert g == gcd(w, d) and gcd(w//g, d) == 1
                grouped.setdefault(g, []).append(w)

            def phase(w):
                return root(100003, w)

            def direct(values, a):
                return sum(root(d, a*w)*phase(w) for w in values)

            original = [prod(row) for row in rows]
            full = {a: direct(original, a)-direct(removed, a) for a in units}
            # Average on each fiber mod k to project to conductors dividing k.
            # Remove the proper divisors to obtain conductor exactly k.
            exact = {}
            for k in divisors:
                exact[k] = {}
                for a in units:
                    fiber = [full[b] for b in units if (b-a) % k == 0]
                    exact[k][a] = sum(fiber)/len(fiber) - sum(
                        exact[l][a] for l in divisors if l < k and k % l == 0)

            lifted = {k: dict.fromkeys(units, 0j) for k in divisors}
            for g, values in grouped.items():
                q = d//g
                for chi in unit_characters(q):
                    # The inducing modulus is the least divisor on whose fibers
                    # the lifted unit character is constant.
                    k = next(l for l in divisors if q % l == 0 and
                             all(abs(chi[a]-1) < 1e-8 for a in chi if (a-1) % l == 0))
                    gauss = sum(root(q, a)*chi[a].conjugate() for a in chi)
                    poly = sum(phase(w)*chi[(w//g) % q] for w in values)
                    for a in units:
                        lifted[k][a] += gauss*poly*chi[a % q]/len(chi)
            for k in divisors:
                for a in units:
                    close(lifted[k][a], exact[k][a])
    print('Exact conductor projections and marked repetitions agree on both products.')


if __name__ == '__main__':
    right_moments()
    left_moments()
    paired_ranges()
    conductor_projections()
