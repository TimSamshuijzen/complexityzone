"""Paired least factors, verified by enumeration of pr + 2 = qs."""
from argparse import ArgumentParser
from fractions import Fraction
from math import gcd, isqrt, log, prod

import numpy as np

from correlation_flow import cutoff_index
from inverse_projection import split
from survival import primes_through


def intervals(x):
    ps = primes_through(isqrt(x))
    return ps, max(2, cutoff_index(ps, x, Fraction(6))), cutoff_index(ps, x, Fraction(5))


def progressions(x):
    """Enumerate both orders of the prime pair with the gap fixed at +2."""
    ps, first, _ = intervals(x)
    prior = [prod(ps[:i]) for i in range(len(ps))]
    pairs = {}
    for i, p in enumerate(ps[first:], first):
        for j, q in enumerate(ps[first:], first):
            if i == j:
                continue
            r = (-2*pow(p, -1, q)) % q
            s = (p*r+2)//q
            while p*r < x:
                assert q*s == p*r+2
                if gcd(r, prior[i]) == gcd(s, prior[j]) == 1:
                    assert p*r not in pairs
                    pairs[p*r] = (p, q)
                r += q
                s += p
    return pairs


def counts(x, block=1_000_000, verify=False):
    """Raw one-hit and two-hit counts, weights, and signed moments."""
    if x < 9 or block <= 0:
        raise ValueError("need x >= 9 and a positive block size")
    ps, cut, fifth = intervals(x)
    stop = len(ps)
    single = double = twins = narrow = triangle = 0
    rows = np.zeros((3, stop+1), dtype=np.int64)
    by_start = {}
    for start in range(0, x, block):
        size = min(block, x-start)
        first = np.full(size+2, stop, dtype=np.int32)
        for i in reversed(range(stop)):
            first[(-start) % ps[i]::ps[i]] = i
        a, b = first[:size], first[2:]
        low = np.minimum(a, b)
        high = np.maximum(a, b)
        active = (low >= cut) & (low < stop)
        one = active & (high == stop)
        two = active & (high < stop)
        band = two & (low < fifth)
        single += int(np.count_nonzero(one))
        double += int(np.count_nonzero(two))
        twins += int(np.count_nonzero(low == stop))
        triangle += int(np.count_nonzero(band))
        # Count all both-active starts beyond the fifth root.
        narrow += int(np.count_nonzero(two & (low >= fifth)))
        rows[0] += np.bincount(low[one], minlength=stop+1)
        for slot in (a, b):
            rows[1] += np.bincount(slot[two], minlength=stop+1)
            rows[2] += np.bincount(slot[band], minlength=stop+1)
        if verify:
            for i in np.flatnonzero(two):
                by_start[start+int(i)] = (ps[a[i]], ps[b[i]])
    num = Fraction if verify else float
    w = num(1)
    U, D, main, A, J = num(single), -num(double), -num(triangle), num(0), num(0)
    for i in range(cut, stop):
        x1, x2, x3 = (int(t) for t in rows[:, i])
        U -= w*x1
        D += w*x2
        main += w*x3
        A += (w-num(1)/2)*(x1+x2)
        J += (w-num(1)/2)*x1
        w *= num(ps[i]-2)/(ps[i]-1)
    if verify:
        assert by_start == progressions(x)
        assert U == num(single)/2-J and D == A-J
        (_, _, one_part, two_part), _ = split(x, 6, exact=True, block=block)
        assert U == one_part and D == -two_part
    series = prod(num(p*(p-(1 if p == 2 else 2)))/(p-1)**2 for p in ps)
    return (single, double, U, D, U-D, twins, main, narrow), series


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("X", nargs="*", type=int)
    args = parser.parse_args()
    for x in (9, 25, 117, 728, 729, 3141, 15625, 46656, 117649):
        counts(x, block=211, verify=True)
    print("Cofactor progressions, weights and signs verified exactly.")
    print("X  single  double  U  D  R6  survivors  D(q<=fifth)  count(q>fifth)")
    for x in args.X:
        values, S = counts(x)
        scale = S*x/log(x)**2
        print(x, *(f"{v/scale:.6f}" for v in values))
