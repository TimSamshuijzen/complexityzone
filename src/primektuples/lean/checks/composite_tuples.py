"""Smooth divisor weights on actual dyadic intervals for four fixed patterns."""
import csv
from math import exp, isqrt, log
import sys

import numpy as np

from survival import primes_through


PATTERNS = ((0, 2), (0, 2, 6), (0, 2, 6, 8), (0, 4, 6, 10, 12, 16))
# b is the exponent of the divisor restrictions. [a,c] is the transition.
PARAMETERS = {2: (.26, .2605, .261), 3: (.16, .15, .165),
              4: (.12, .11, .125), 6: (.09, .07, .08)}


def cutoff(t, a, c):
    if t <= a:
        return 1.
    if t >= c:
        return 0.
    z = (t-a)/(c-a)
    u, v = exp(-1/(1-z)), exp(-1/z)
    return u/(u+v)


def coefficients(x, a, c):
    limit = int(x**c)+1
    mu = np.ones(limit+1, dtype=int)
    for p in primes_through(limit):
        mu[p::p] *= -1
        mu[p*p::p*p] = 0
    return [(d, mu[d]*cutoff(log(d)/log(x), a, c))
            for d in range(1, limit+1) if mu[d]]


def experiment(x, offsets, depths=(0, 12, 8), block=262144):
    """Test x<n<=2x, including the partner(s) after 2x. Depth 0 means no mask."""
    k = len(offsets)
    if x < 10 or min(offsets) < 0 or len(set(offsets)) != k:
        raise ValueError("use distinct nonnegative offsets and x >= 10")
    b, a, c = PARAMETERS[k]
    coeff = coefficients(x, a, c)
    primes = primes_through(isqrt(2*x+max(offsets)))
    out = np.zeros((len(depths), 6+k-1))
    for lo in range(x+1, 2*x+1, block):
        size = min(block, 2*x+1-lo)
        span = size+max(offsets)
        is_prime = np.ones(span, dtype=bool)
        masks = np.ones((len(depths), span), dtype=bool)
        weights = np.zeros(span)
        for p in primes:
            start = (-lo) % p
            is_prime[max(start, p*p-lo)::p] = False
            for j, depth in enumerate(depths):
                if depth and p**depth <= x:
                    masks[j, start::p] = False
        for d, value in coeff:
            weights[(-lo) % d::d] += value
        columns = np.array([weights[h:h+size] for h in offsets])
        ps = np.array([is_prime[h:h+size] for h in offsets])
        t = k-ps.sum(axis=0)
        all_weights = np.prod(columns, axis=0)
        # Direct evaluation, independent of the all-prime count.
        composite = np.where(t >= 2, (t-1)*all_weights, 0.)
        singles = np.zeros(size)
        for i in range(k):
            singles += ps[i]*np.prod(np.delete(columns, i, axis=0), axis=0)
        for j in range(len(depths)):
            keep = np.logical_and.reduce([masks[j, h:h+size] for h in offsets])
            out[j, :6] += [keep.sum(), (t == 0).sum(), all_weights[keep].sum(),
                           singles[keep].sum(), composite[keep].sum(), abs(composite[keep]).sum()]
            for i in range(2, k+1):
                out[j, i+4] += composite[keep & (t == i)].sum()
    return out


def output(writer, endpoints=(10**5, 10**6, 10**7), depths=(0, 12, 8)):
    writer.writerow("X,pattern,s,starts,prime_tuples,all_weights,single_primes,composite,absolute,t2,t3,t4,t5,t6".split(","))
    for x in endpoints:
        for offsets in PATTERNS:
            results = experiment(x, offsets, depths)
            for s, row in zip(depths, results):
                writer.writerow([x, " ".join(map(str, offsets)), s, int(row[0]), int(row[1]),
                                 *(f"{v:.12g}" for v in row[2:]), *([""]*(6-len(offsets)))])


if __name__ == "__main__":
    output(csv.writer(sys.stdout, lineterminator="\n"))
