"""Direct symmetric counts for PRIME_TRIPLE.md, keeping factor multiplicities."""
from argparse import ArgumentParser
from math import isqrt, log, prod

import numpy as np

from fifth_root import trial
from survival import primes_through


def divisor_score(n, y, primes):
    """Test the signed identity on a rough neighbor using divisibility alone."""
    r = n
    k = 0
    for p in primes:
        if p > y:
            break
        while r % p == 0:
            r //= p
            k += 1
    medium = [p for p in primes if y < p <= isqrt(r) and r % p == 0]
    if k == 0:
        ordered = sum(n % (p*q) == 0 and p*q*q <= n
                      for p in medium for q in medium if p <= q)
        # If n is a triple, count a repeated divisor with multiplicity.
        d0 = len(medium)+sum(n % (p*p) == 0 and p*p < n for p in medium)
        d0 += sum(n % (p**3) == 0 for p in medium)
        return 1-d0+ordered
    if k == 1:
        return -len(medium)
    if k == 2:
        return len(medium)-1
    return 0


def audit(x, verify=False):
    if not 729 <= x <= 10**8:
        raise ValueError("use 729 <= X <= 10^8")
    ps = primes_through(isqrt(x))
    y = int(x**(1000/3501))
    assert y**3501 <= x**1000 < (y+1)**3501
    z = max(p for p in ps if p**5 <= x)
    high = max(p for p in ps if p**200 <= x**99)
    low = max(y**3, isqrt(x))
    least = np.zeros(x+1, dtype=np.uint16)
    for p in reversed(ps):
        least[p*p::p] = p

    g = np.zeros(isqrt(x)+1)
    w = 1.
    for p in ps:
        if p**6 > x:
            g[p] = 2*w-1
            w *= (p-2)/(p-1)

    P, A, U, T, Q = range(5)

    def labels(m):
        p = least[m]
        r = m.copy()
        cofactor = m.copy()
        k = np.zeros(len(r), dtype=np.int64)
        omega = k.copy()
        hits = k.copy()
        for step in range(4):
            q = least[r]
            d = np.where(q == 0, r, q)
            k += (d > 1) & (d <= y)
            omega += d > 1
            cofactor //= np.where(d <= y, d, 1)
            # Count with multiplicity except on a residual prime square.
            hits += (d > y) & ((d*d < cofactor) | ((d*d == cofactor) & (r == cofactor)))
            r //= d
            if step == 1:
                ordered = (k == 0) & (d > y) & (r >= d)
        assert np.all(r == 1)
        kind = np.where(omega == 1, P, np.where(omega == 2, np.where(p <= high, A, U),
                                               np.where(omega == 3, T, Q)))
        assert np.all(k[kind == T] <= 2) and np.all(k[kind == Q] >= 2)
        assert np.all(k[(kind == P) | (kind == U)] == 0)
        if verify:
            for n, marks, tag in zip(m, k, kind):
                fs = trial(int(n))
                assert min(fs) > z and sum(d <= y for d in fs) == marks
                assert tag == [None, P, A if fs[0] <= high else U, T, Q][len(fs)]
                assert divisor_score(int(n), y, ps) == int(tag == P)-int(tag == T)
        score = (k == 0)*(1-hits+ordered)-(k == 1)*hits+(k == 2)*(hits-1)
        assert np.array_equal(score, (kind == P).astype(int)-(kind == T))
        return kind, k, g[p], (k == 0)*hits, score

    table = np.zeros((5, 5), dtype=np.int64)
    marks = rev = second = surplus = single = 0
    d0 = signed = 0
    g2 = ct = adjusted = 0.
    for start in range(low+1, x-1, 200_000):
        m = np.arange(start, min(start+200_000, x-1), dtype=np.int64)
        p, q = least[m], least[m+2]
        m = m[((p == 0) | (p > z)) & ((q == 0) | (q > z))]
        left, right = labels(m), labels(m+2)
        for (i, k, gi, _, _), (j, h, _, hits, score) in [(left, right), (right, left)]:
            d0 += hits[i == A].sum()
            signed += score[i == A].sum()
            table += np.bincount(5*i+j, minlength=25).reshape(5, 5)
            t, u = i == T, i == U
            rev += h[t | u].sum()
            second += h[(t & (k != 2)) | u].sum()
            marks += k[t].sum()
            single += np.count_nonzero(t & (k == 1))
            surplus += (2-k[t & ((j == P) | (j == A))]).sum()
            surplus += h[(t | u) & (j == A)].sum() + h[u & (j == Q)].sum()
            surplus += (h-k)[t & (j == Q)].sum()
            g2 += gi[(i == A) | u].sum()
            ct += (1-gi[t]).sum()
            adjusted += (1-gi[t]-k[t]/2-(k[t] == 1)/4).sum()
    assert np.array_equal(table, table.T)
    mixed = table[T, P]+table[T, A]
    assert rev+2*mixed == marks+surplus
    assert surplus >= 0 and second+surplus >= single
    assert signed == table[A, P]-table[A, T]
    v = table[A, P]-table[A, T]-g2+ct
    lhs = v+table[P, P]+table[P, U]+table[P, Q]+surplus/4
    rhs = table[P].sum()-g2+adjusted+rev/2+second/4
    assert abs(rhs-lhs-(surplus+second-single)/4) < 1e-7
    series = prod(p*(p-(1 if p == 2 else 2))/(p-1)**2 for p in ps)
    return np.array([table[A, P], table[A, T], table[P, T], mixed, surplus, v, d0, lhs, rhs]) / (
        2*series*x/log(x)**2)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("X", nargs="*", type=int)
    args = parser.parse_args()
    for x in (729, 3125, 15625, 46656, 117649):
        audit(x, verify=True)
    for n, value in [(13**2, 0), (13**3, -1), (13**2*17, -1), (7**2*13**2, 0)]:
        assert divisor_score(n, 10, primes_through(isqrt(n))) == value
    print("Trial factorizations and both comparisons verified.")
    print("X  AP  AT  PT  mixed  surplus  V  D0  lhs  rhs")
    for x in args.X:
        print(x, *(f"{v:.6f}" for v in audit(x)))
