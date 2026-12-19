"""Exact checks and a finite experiment for LARGEST_PRIME.md."""
import argparse
from fractions import Fraction as Q
from itertools import combinations
from math import gcd, isqrt, log, prod

import numpy as np

from correlation_flow import cutoff_index
from inverse_projection import split
from survival import primes_through


def subset_forms(m, q, earlier):
    """Expand first by the original conductor and then by divisors of m."""
    C = Q(1)
    original, grouped = Q(0), Q(0)
    for l in earlier:
        C *= Q(l-2, l-1)
    delta = Q(1, q-1) - (m % q == 0)
    for j in range(len(earlier)+1):
        for factors in combinations(earlier, j):
            b = prod(factors)
            phi = prod(l-1 for l in factors)
            original += C * delta * prod(
                -1 if m % l == 0 else Q(1, l-2) for l in factors)
            db = int(m % b == 0) - Q(1, phi)
            dbq = int(m % (b*q) == 0) - Q(1, phi*(q-1))
            grouped += (-1)**j * (db/(q-1)-dbq)
    assert original == grouped == delta * (gcd(m, prod(earlier)) == 1)
    return grouped


def ordered(X):
    """Sum over the largest old prime q for each anchor, including p*r = X+1."""
    ps = primes_through(isqrt(X))
    cut = max(2, cutoff_index(ps, X, Q(6)))
    answer = Q(0)
    for i, p in enumerate(ps[cut:], cut):
        P = prod(ps[:i])
        for h in (0, 2):
            for r in range(1, (X+h+p-1)//p):
                if gcd(r, P) > 1:
                    continue
                m = p*r+2-2*h
                for j in range(cut, i):
                    q = ps[j]
                    after = prod(Q(l-2, l-1) for l in ps[j+1:i])
                    answer += after*subset_forms(m, q, ps[1:j])
    return answer


def weighted(X, exact=False, block=1_000_000):
    """Group members of surviving pairs by least factor, independently of q."""
    if X < 9 or block <= 0:
        raise ValueError("need X >= 9 and a positive block size")
    ps = primes_through(isqrt(X))
    cut = max(2, cutoff_index(ps, X, Q(6)))
    stop = len(ps)
    hist = np.zeros(stop+1, dtype=np.int64)
    both = 0
    for lo in range(0, X, block):
        size = min(block, X-lo)
        first = np.full(size+2, stop, dtype=np.int32)
        for i in reversed(range(stop)):
            p = ps[i]
            first[(-lo) % p::p] = i
        a, b = first[:size], first[2:]
        keep = (a >= cut) & (b >= cut)
        both += int(np.count_nonzero((a == stop) & (b == stop)))
        for end in (a, b):
            hist += np.bincount(end[keep], minlength=stop+1)
    num = Q if exact else float
    pos = num(int(hist[-1]))/2
    neg, weight = num(0), num(1)
    for i in range(cut, stop):
        part = (num(1)/2-weight)*int(hist[i])
        pos += max(part, 0)
        neg -= min(part, 0)
        weight *= num(ps[i]-2)/(ps[i]-1)
    series = prod(num(p*(p-(1 if p == 2 else 2)))/(p-1)**2 for p in ps)
    return pos, neg, both, series


def check():
    for x in (9, 25, 82, 166, 288, 361, 530, 729, 6250, 15625, 46656):
        (_, _, one, two), S = split(x, 6, exact=True, block=41)
        pos, neg, both, series = weighted(x, exact=True, block=23)
        assert S == series and pos-neg-both == one+two
        if x <= 729:
            assert ordered(x) == one+two


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("X", type=int, nargs="*")
    args = parser.parse_args()
    check()
    print("Both subset expansions, ordered loss and weighted pair checks passed.")
    print("X  positive  negative  signed  survivors  R6")
    for x in args.X:
        pos, neg, both, series = weighted(x)
        scale = series*x/log(x)**2
        print(x, *(f"{value/scale:.7f}"
                   for value in (pos, neg, pos-neg, both, pos-neg-both)))
