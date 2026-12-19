"""Outward enclosures used in SEMIPRIME_PAIRING.md, with Python and NumPy."""
from fractions import Fraction as Q

import numpy as np

from largest_prime_bound import N, SCALE, ceildiv, delay


def log_table(stop, upper):
    """Bounds at k/N for max(log(k/N),0). Use 0 also for k=0."""
    out = np.zeros(stop+1, dtype=np.int64)
    j = np.arange(N, stop, dtype=np.int64)
    step = ceildiv(SCALE, j) if upper else SCALE//(j+1)
    out[N+1:] = np.cumsum(step)
    return out


def integral(z):
    return Q(int(z.sum()), N*SCALE)


def tail(v, W, log_lo, log_hi):
    """Bound two masses and the forward/reverse comparison at v/N."""
    i = np.arange(4*N, v, dtype=np.int64)
    # Includes the fifth-factor tail as an overestimate.
    all_hi = ceildiv(W[i+1-N]*N, i-N)
    short_lo = (SCALE+log_lo[i-2*N])*N//(i+1-N)
    rest = integral(np.maximum(0, all_hi-short_lo))
    other = Q(int(log_hi[v-N]), SCALE)-1+rest
    # For x=v/(2N)-1, use 2 log x = 4 atanh((x-1)/(x+1)).
    y = Q(v-4*N, v)
    plus = 4*sum(y**k/k for k in range(1, 24, 2))
    print("cut", v/N, "forward >=", float(plus), "other <=", float(other),
          "difference >=", float(plus-2*other))
    return plus, other


def rows(lo, hi):
    i = np.arange(2*N, 5*N, dtype=np.int64)
    t = i-N
    semi_lo = SCALE*N//(t+1)
    semi_hi = ceildiv(SCALE*N, t)
    three_lo = lo[i-2*N]*N//(t+1)
    three_hi = ceildiv(hi[i+1-2*N]*N, t)
    # Positive and negative parts of (1/2-g) on row two, g on row three.
    pos = integral(ceildiv(np.maximum(9*N-2*i, 0)*semi_hi, 6*N))
    # On cells beyond 9/2 use the left endpoint for a lower sum.
    neg = integral(np.maximum(2*i-9*N, 0)*semi_lo//(6*N))
    three = integral(np.maximum(i-3*N, 0)*three_lo//(3*N))
    m2, m3 = integral(semi_hi), integral(three_hi)
    print("row constants", float(pos), float(neg), float(three))
    assert pos < Q("0.62824") and neg > Q("0.01087") and three > Q("0.16120")
    assert m2 < Q("1.3863") and m3 < Q("0.40610")
    assert integral(three_lo) > Q("0.40608")
    assert integral(np.maximum(i-3*N, 0)*semi_lo//(3*N)) > Q("0.20456")
    assert integral(ceildiv(np.maximum(3*N-i, 0)*semi_hi, 3*N)) < Q("0.128767")


def log_lower(x):
    # Positive x > 1, use the atanh series after range reduction by 2.
    if x > 2:
        return log_lower(Q(2))+log_lower(x/2)
    y = (x-1)/(x+1)
    return 2*sum(y**k/k for k in range(1, 36, 2))


def markings(lo, hi, f, F):
    i = np.arange(2*N, 5*N, dtype=np.int64)
    t = i-N
    short_hi = ceildiv((SCALE+hi[i+1-2*N])*N, t)
    h = integral(ceildiv((6*N-i)*short_hi, 3*N))
    w = integral((SCALE+2*lo[i-2*N])*N//(t+1))
    low = 14*Q(int(f[7*N]), SCALE)
    high = 14*Q(int(F[7*N]), SCALE)
    value = high*h-low*log_lower(Q(297, 2))*w
    print("upper h, lower w", float(h), float(w))
    print("level seven", float(low), float(high), "upper difference", float(value))
    assert h < Q("1.55541") and w > Q("2.19845")
    assert low > Q("7.86035") and high < Q("7.86051")
    assert log_lower(Q(297, 2)) > Q("5.00058")
    assert value < -Q("74.186")
    # log(99*(e-1)/2) < log 99 < 4.6 by a lower sum for exp(4.6).
    from math import factorial
    assert sum(Q("4.6")**j/factorial(j) for j in range(20)) > 99
    assert (high-low)*Q("4.6") < Q("0.0007")
    # log(101/99) < 0.02001 from the same Taylor lower bound.
    assert sum(Q("0.02001")**j/factorial(j) for j in range(4)) > Q(101, 99)
    forced = 2*(1-Q("0.02001"))-2*(Q("0.40610")+Q("0.014892"))-Q("0.0007")
    print("forced excess", float(forced))
    assert forced > Q("1.1172")


def check():
    lo, hi = log_table(5*N, False), log_table(5*N, True)
    W, F, _ = delay(True)
    _, _, f = delay(False)
    for v in (5*N, 21*N//4, 11*N//2, 23*N//4, 6*N):
        forward, other = tail(v, W, lo, hi)
        if v == 11*N//2:
            assert forward > Q("1.11923") and other < Q("0.54343")
            assert forward-2*other > Q("0.03237")
    rows(lo, hi)
    markings(lo, hi, f, F)
    assert 5*Q(int(f[17*N//4]), SCALE) > Q("2.77415")
    assert 5*Q(int(F[17*N//4]), SCALE) < Q("2.84106")
    low, high = Q("2.77415"), Q("2.84106")
    selected = (low-high*(Q("0.38630")+Q("0.014892")))/2
    up = Q("1.38630")-Q("0.20456")+2*Q("0.128767")+Q("0.40610")-Q("0.16120")
    down = Q("0.20456")+Q("0.40608")+Q("0.16120")
    bound = high*(up/2+Q(5, 3)*Q("0.014892"))-low*down/2
    print("parity-resolved block and score", float(selected), float(bound))
    assert selected > Q("0.8171") and bound < Q("1.3924")
    for low, high, target in (("2.34734", "3.26721", "1.7298"),
                              ("2.77415", "2.84106", "1.3781")):
        upper = (Q(high)*(Q("0.62824")+Q(5, 3)*Q("0.014892"))
                 -Q(low)*(Q("0.01087")+Q("0.16120")))
        print("score allowance", float(upper))
        assert upper < Q(target)


if __name__ == "__main__":
    check()
