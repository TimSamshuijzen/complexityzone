"""Integer enclosures for COFACTOR_OVERLAP.md. Python 3 and NumPy."""
from fractions import Fraction as Q
from math import factorial

import numpy as np

from largest_prime_bound import N, SCALE, ceildiv, delay
from semiprime_pairing_bound import integral, log_lower, log_table


def overlap(f, mesh=28000):
    # Coordinates are (t,b) = (log_X p, log_X least(n)).
    # j/mesh is the left endpoint for b. In mesh units T is the
    # minimum of 2/7, 1-20b/3, and 2/5-4b/3.
    d = mesh
    assert d % 350 == 0 and d <= 56000
    lower = upper = 0
    for j in range(d//14, 3*d//25):
        def limit(k):
            return min(2*d//7, (3*d-20*k)//3, (6*d-20*k)//15)

        # Complete cells for the lower bound. On a cell the minimum
        # of s is at the upper right. Use the same corner for 1/(t b^2).
        i = np.arange(d//5+1, limit(j+1)+1, dtype=np.int64)
        s = N*np.minimum(d-i, 2*d-5*i)//(2*(j+1))-N
        assert np.all((s >= 7*N//3) & (s <= 5*N))
        lower += int((f[s]*d//(i*(j+1)**2)).sum())

        # Include the partial last cell in the p sum. Use the upper
        # endpoints of the reciprocal factors (left endpoints in t,b).
        i = np.arange(d//5, limit(j)+1, dtype=np.int64)
        harmonic = int(ceildiv(SCALE, i).sum())
        upper += ceildiv(harmonic**2*d, j*j)
    single = Q(lower, SCALE)
    pair = Q(57, 200)*Q(upper, SCALE**2)
    print("single lower, pair upper", float(single), float(pair))
    assert sum(Q("0.57")**k/v for k, v in enumerate([1, 1, 2, 6, 24])) > 1/Q("0.57")
    print("cancelled weight", float(Q("1.42658")*single-Q("3.26721")*pair))
    print("lost starts marked", float(Q("1.79237")*single-Q("3.26721")*pair))


    assert single > Q("0.8045") and pair < Q("0.15891")


def missing(d=7000):
    # Upper mass at Y0 with least prime <=Z and no mark. Small slots lie
    # in [1/14,1/5], with at most one remaining prime above X^.495.
    n = 10**8
    assert d % 1400 == 0
    base = np.zeros(d//5, dtype=np.int64)
    base[d//14:] = ceildiv(n, np.arange(d//14, d//5, dtype=np.int64))
    dist = np.array([n], dtype=np.int64)
    large = smooth = Q(0)
    for k in range(1, 14):
        assert int(dist.sum()) <= 2*n and int(base.sum()) <= 2*n
        dist = ceildiv(np.convolve(dist, base)[:d+1], n)
        j = np.arange(len(dist), dtype=np.int64)
        # 1 - sum(x) is in [(d-j-k)/d, (d-j)/d].
        den = np.maximum(99*d//200, d-j-k)
        last = np.where(d-j >= 99*d//200, ceildiv(d*dist, den), 0)
        large += Q(int(last.sum()), n*factorial(k))
        den = np.maximum(d//14, d-j-k)
        ok = (d-j >= d//14) & (d-j-k <= d//5)
        last = np.where(ok, ceildiv(d*dist, den), 0)
        smooth += Q(int(last.sum()), n*factorial(k+1))
    # With all factors above X^(1/6), subtract at least the following
    # semiprimes and triples with one prime > X^.495.
    remove = log_lower(Q(5, 4))+Q(3, 4)*log_lower(Q(6, 5))**2
    print("no mark", float(large), float(smooth), float(remove), float(large+smooth-remove))
    hit = (Q("7.86035")-Q("3.51065"))*Q("1.79237")-Q("3.26721")*(large+smooth-remove)
    print("hit count",float(hit))
    assert large+smooth-remove < Q("1.97605") and hit > Q("1.3400")
    assert (Q("7.86035")-Q("3.51065"))*Q("1.79237")-Q("3.26721")*Q("1.97605") > Q("1.3400")
    return hit


def score(f, F):
    lo, hi = log_table(5*N, False), log_table(5*N, True)
    i = np.arange(2*N, 5*N, dtype=np.int64)
    t = i-N
    s0 = (SCALE+lo[i-2*N])*N//(t+1)
    s1 = ceildiv((SCALE+hi[i+1-2*N])*N, t)
    h0 = integral((6*N-i-1)*s0//(3*N))
    h1 = integral(ceildiv((6*N-i)*s1, 3*N))
    w0 = integral((SCALE+2*lo[i-2*N])*N//(t+1))
    w1 = integral(ceildiv((SCALE+2*hi[i+1-2*N])*N, t))
    eta = integral(np.minimum(6*N-i-1, 3*N)*s0//(3*N))
    print("h, w, capped weight", float(h0), float(h1), float(w0), float(w1), float(eta))
    assert eta > Q("1.42658") and integral(s0) > Q("1.79237")
    pos = integral(np.maximum(0, np.minimum(9*N, 24*N-5*(i+1)))*s0//(15*N))
    neg = integral(ceildiv(np.maximum(0, 5*(i+1)-24*N)*s1, 15*N))
    print("about 2/5", float(pos), float(neg))
    assert pos > Q("0.713159") and neg < Q("0.003520")
    improved = (Q("0.4")*Q("1.3400")+Q("0.8045")*pos
                -Q("0.6")*Q("3.26721")*Q("0.15891")
                -(Q("7.86051")-Q("3.20989"))*neg)
    print("combined cancellation", float(improved))
    assert improved > Q("0.7818")
    assert (Q("0.4")*Q("1.3400")+Q("0.8045")*Q("0.713159")
            -Q("0.6")*Q("3.26721")*Q("0.15891")
            -(Q("7.86051")-Q("3.20989"))*Q("0.003520")) > Q("0.7818")
    log0 = log_lower(Q(297, 2))
    # Range reduction by 2 needs seven halvings. Each atanh series
    # has tail at most 2*(1/3)^37 / (37*(1-1/9)).
    log1 = log0+8*Q(2, 3**37*37)*Q(9, 8)
    l, H = (14*Q(int(tab[7*N]), SCALE) for tab in (f, F))
    bot = l*log0*w0-H*h1
    top = H*log1*w1-l*h0
    print("F - C0", float(bot), float(top))
    assert bot > Q("74.1877") and top < Q("74.1907")
    cap = (Q("3.26721")*(1+Q("0.014892")+Q("0.128767")+Q("0.02001")
                          +Q("0.40610")-Q("0.16120"))-Q("2.34734")*Q("0.20456"))
    assert cap < Q("4.122")
    print("combined upper", float(top+cap))
    print("upper before row cancellation", float(top+Q("3.26721")*h1))
    # In the independent model V = M_A*(1-M_3)+(1+M)*(h-M_2).
    # M, M2 and M3 use the outward intervals in FIFTH_ROOT.md.
    ma = log_lower(Q(396, 101))
    ma_upper = ma+8*Q(2, 3**37*37)*Q(9, 8)
    model_low = ma*(1-Q("0.40610"))+Q("2.8072636")*(h0-Q("1.38630"))
    model_high = ma_upper*(1-Q("0.40608"))+Q("2.8072811")*(h1-Q("1.3862906"))
    print("model for V", float(model_low), float(model_high))
    assert Q("1.28602") < model_low <= model_high < Q("1.28614")
    assert top+Q("3.26721")*(Q("0.02001")+Q("0.014892"))+Q("1.2862") < Q("75.591")


if __name__ == "__main__":
    f, F = delay(False)[2], delay(True)[1]
    overlap(f)
    missing()
    score(f, F)
