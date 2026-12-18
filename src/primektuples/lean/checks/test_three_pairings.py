"""Arithmetic checks for THREE_PAIRINGS.md."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import isqrt, prod


def levels():
    costs = []
    for m in (206, 240, 260, 315):
        k = 625-202-m
        costs.append(Q(2000, k))
        assert 204 < m and k > 48
        assert 2*m+250+2*(k-48) == 1000
        assert 2*m+5*250+2*(k-48) == 2000
        z = 73 if m != 315 else 45
        assert 2*z < k < 3*z and z < Q(11000, 150)
    assert all(x < Q(y, 100) for x, y in zip(costs, (922, 1093, 1228, 1852)))
    assert sum(costs)*Q(3, 4) < Q('38.22')
    assert Q('38.22')/21**2 < Q('.087')
    assert Q('9.22')*3/21**2 < Q('.063')
    assert Q('9.22')*3/300 < Q('.094')
    assert Q('9.22')*3/89 - Q('.2199') < Q('.094')
    print('Four linear sieve levels and all numerical thresholds verified.')


def overlaps():
    edges = list(combinations(range(4), 2))
    matchings = [(edges[i], edges[5-i]) for i in range(3)]
    for state in product((0, 1), repeat=6):
        marks = dict(zip(edges, state))
        count = sum(marks[a]*marks[b] for a, b in matchings)
        tests = []
        for vertex in range(4):
            triangle = [marks[e] for e in edges if vertex not in e]
            assert count <= sum(triangle)
            tests.append(sum(a*b for a, b in combinations(triangle, 2)))
        assert all((count >= 2) <= x for x in tests)
        assert sum(tests) == sum(marks[a]*marks[b] for a, b in combinations(edges, 2)
                                 if set(a) & set(b))
    print('All 64 mark configurations and all four omitted positions verified.')


def prime(r):
    return r >= 2 and all(r % a for a in range(2, isqrt(r)+1))


def congruences():
    for r in (3, 5, 7, 11, 13, 17, 19, 23):
        units = range(1, r)
        good = set()
        for p, q, j, f in product(units, repeat=4):
            if (p*q-j*f) % r or (p*j-q*f) % r or (p*f-q*j) % r:
                continue
            assert (q*q-j*j) % r == (q*q-f*f) % r == 0
            good.add((q, j, f))
        assert len(good) == 4*(r-1)
    # Round up each reciprocal to a multiple of 10^-12, including the tail.
    den = 10**12

    def upper_inv(n):
        return Q((den+n-1)//n, den)

    s = sum(upper_inv((r-1)**2) for r in range(79, 20000) if prime(r))
    s += upper_inv(19998)
    assert s < Q('.002436')
    assert 4*Q('9.22')*s < Q('.090')
    print(f'Common prime bound verified. Reciprocal-square sum < {float(s):.10f} '
          '(rounded for display).')


# All exponent endpoints include slack of 1/10000 in each direction.
BOX = [(2049, 2061), (2299, 2401), (2499, 2601), (2939, 3151)]
SHIFTS = ((0, 200, 310, 420), (0, 105, 210, 435))
INDICES = tuple(range(4))
PERMS = list(permutations(INDICES))


def sign(s):
    return (-1)**sum(a > b for a, b in combinations(s, 2))


def move(x, s, d):
    return tuple(x[i]+d[i]-d[s[i]] for i in INDICES)


def common_point(*boxes):
    """Does the intersection contain a weakly increasing four-tuple?"""
    low = 0
    for intervals in zip(*boxes):
        low = max(low, *(a for a, b in intervals))
        if low > min(b for a, b in intervals):
            return False
    return True


def multiplicities():
    # Keep one entry for EACH labeling. Two middle primes can exchange
    # positions even with the permutation of offsets held fixed.
    boxes = []
    for d in SHIFTS:
        count = 0
        for s in PERMS:
            lo, hi = (move(a, s, d) for a in zip(*BOX))
            assert min(lo) >= 1614 and max(hi) <= 3586
            assert 9990-max(hi) > 6400
            for x in product(*BOX):
                y = move(x, s, d)
                assert sum(y) == sum(x)
                assert all(sum(y[:k]) <= sum(x[:k]) for k in (1, 2, 3))
                assert 0 < prod(y) <= prod(x)
            for labels in PERMS:
                box = [(lo[i], hi[i]) for i in labels]
                if common_point(box):
                    boxes.append(box)
                    count += 1
                    if common_point(BOX, box):
                        assert s == labels == INDICES
        assert count == (28 if d == SHIFTS[0] else 32)
    assert sum(common_point(BOX, b) for b in boxes) == 2
    assert sum(common_point(*bs) for bs in combinations(boxes, 2)) == 19
    assert not any(common_point(*bs) for bs in combinations(boxes, 3))
    print('60 possible labelings, 19 pairwise intersections, no triple intersection.')


def marginals():
    # Finite version of the main integrals. Only the coordinates outside
    # the projection have the prime density 1/y for integration.
    for size in (0, 1, 2, 3):
        for fixed in combinations(INDICES, size):
            amounts = defaultdict(Q)
            for x, s, d in product(product(*BOX), PERMS, SHIFTS):
                y = move(x, s, d)
                w = sign(s)*Q(prod(y), 2*prod(x))
                assert abs(w) <= Q(1, 2)
                density = Q(1, prod(y[i] for i in INDICES if i not in fixed))
                key = (tuple(y[i] for i in fixed), sum(y))
                amounts[key] += density*w
            assert any(amounts.values()) == (size == 3)
    print('All six pair projections cancel. All four triple projections detect a change.')


if __name__ == '__main__':
    levels()
    overlaps()
    congruences()
    multiplicities()
    marginals()
