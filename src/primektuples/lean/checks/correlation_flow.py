"""Count the oriented deletions in CORRELATION_FLOW.md on 0 <= a < X.

python checks/correlation_flow.py 100000000
python checks/correlation_flow.py 10000000 --pattern 0 2 6
"""
import argparse
from bisect import bisect_right
from fractions import Fraction
from math import fsum, isclose, isqrt, log

import numpy as np

from survival import primes_through


def counts(X, H, block=1_000_000):
    """Integer counts. A tie at a small prime goes to the first offset."""
    if X < 4 or not H or min(H) < 0 or len(set(H)) != len(H) or block < 1:
        raise ValueError("need X >= 4, distinct nonnegative offsets and a positive block")
    ps = primes_through(isqrt(X))
    stop = len(ps)
    singles = np.zeros(stop + 1, dtype=np.int64)
    hits = np.zeros((len(H), stop + 1), dtype=np.int64)
    for lo in range(0, X, block):
        size = min(block, X - lo)
        first = np.full(size + max(H), stop, dtype=np.int32)
        for i in reversed(range(stop)):
            p = ps[i]
            first[(-lo) % p::p] = i
        singles += np.bincount(first[:size], minlength=stop + 1)
        earliest = first[H[0]:H[0]+size].copy()
        owner = np.zeros(size, dtype=np.int32)
        for j, h in enumerate(H[1:], 1):
            other = first[h:h+size]
            owner[other < earliest] = j
            np.minimum(earliest, other, out=earliest)
        for j in range(len(H)):
            hits[j] += np.bincount(earliest[owner == j], minlength=stop + 1)
    # Position i gives counts after the first i primes. The last bin
    # contains survivors and is excluded from all deletion totals.
    B = singles[::-1].cumsum()[::-1]
    A = hits.sum(axis=0)[::-1].cumsum()[::-1]
    return ps, B, A, hits[:, :-1]


def model(X, H, ps, B, exact=False):
    """M_i. Use rational arithmetic for short examples."""
    num = Fraction if exact else float
    k = len(H)
    series = num(1)
    result = [num(X)]
    for p, b in zip(ps, B[1:]):
        nu = len({h % p for h in H})
        if nu == p:
            raise ValueError("inadmissible pattern")
        series *= (1 - num(nu)/p) / (1 - num(1)/p)**k
        result.append(X * series * (num(int(b))/X)**k)
    return result


def cutoff_index(ps, X, u):
    """Exact index of the last p <= X^(1/u), with u a positive Fraction."""
    lo, hi = 0, len(ps)
    while lo < hi:
        mid = (lo + hi) // 2
        if ps[mid]**u.numerator <= X**u.denominator:
            lo = mid + 1
        else:
            hi = mid
    return lo


def smaller_singles(X, h, ps, B, i):
    """Length and surviving singletons on {r : h <= p*r < X+h}.

    The unshifted count is the actual singleton loss. At p > h and
    with an old prime present, r=0 was already absent. At most one
    multiple is added at the top.
    """
    p = ps[i]
    assert i > 0 and h < p
    lo, hi = (h+p-1)//p, (X+h+p-1)//p
    r = (X+p-1)//p
    extra = int(r < hi and all(r % q for q in ps[:i]))
    return hi-lo, int(B[i] - B[i+1]) + extra


def comparisons(X, H, ps, B, M, start):
    """Models using the cofactor singletons and the all-unit mean."""
    out = [0.0]*len(ps)
    uniform = [0.0]*len(ps)
    conditional = 1.0
    for i, p in enumerate(ps):
        if i >= start:
            series = M[i] / (X * (B[i]/X)**len(H))
            for h in H:
                length, b = smaller_singles(X, h, ps, B, i)
                out[i] += length * series * (b/length)**len(H)
                uniform[i] += b*conditional
        conditional *= (p-len({h % p for h in H})) / (p-1)
    return out, uniform


def report(X, H):
    ps, B, A, hits = counts(X, H)
    M = model(X, H, ps, B)
    k = len(H)
    start = bisect_right(ps, max(3, max(H)))
    small, uniform = comparisons(X, H, ps, B, M, start)
    print("X", X, "H", H, "final counts", A[-1], "model", round(M[-1], 3))
    # T with the partial singular series through sqrt(X).
    scale = M[-1] * (X / (B[-1]*log(X)))**k
    reference = A[start] - fsum(uniform)
    excess = fsum(int(hits[:, i].sum()) - uniform[i] for i in range(start, len(ps)))
    assert isclose(reference - excess, A[-1], rel_tol=1e-12, abs_tol=1e-14*X)
    print("unit reference / T", round(reference/scale, 7),
          "signed unit excess / T", round(excess/scale, 7),
          "final / T", round(A[-1]/scale, 7))
    print("u from -> to | hits by offset | predicted total | loss ratio | C at end"
          " | signed / final M | absolute / final M | turned correlation | neutral value")
    edges = [Fraction(x) for x in ("5", "4", "3", "2.5", "2.25", "2")]
    for a, b in [*zip(edges, edges[1:]), (edges[0], edges[-1])]:
        i, j = (cutoff_index(ps, X, u) for u in (a, b))
        if i < start or i == j:
            continue
        actual = hits[:, i:j].sum(axis=1)
        predicted = M[i] - M[j]
        if predicted <= 0:
            continue
        absolute = fsum(abs(int(hits[h, r]) - (M[r]-M[r+1])/k)
                        for h in range(k) for r in range(i, j))
        signed = int(actual.sum()) - predicted
        turned = fsum(small[i:j])
        if not turned:
            continue
        print(f"{float(a):4g} -> {float(b):4g}", actual.tolist(),
              f"{predicted:.3f} {actual.sum()/predicted:.7f} {A[j]/M[j]:.7f}"
              f" {signed/M[-1]:+.7f} {absolute/M[-1]:.7f}"
              f" {actual.sum()/turned:.7f} {predicted/turned:.7f}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("X", type=int)
    parser.add_argument("--pattern", type=int, nargs="+", default=[0, 2])
    args = parser.parse_args()
    report(args.X, args.pattern)
