"""Integer enclosures for FIFTH_ROOT.md. Requires NumPy and Python 3."""
from fractions import Fraction as Q

import numpy as np

from largest_prime_bound import N, SCALE, ceildiv, delay, improvement
from simultaneous_bounds import sieve_gains


def fifth_cutoff(low, high):
    args = low[2], high[2], low[1], high[1]
    two = improvement(*args, 1500, band=(5, 6))
    three = sieve_gains(low, high, 3240, band=(5, 6))
    u = np.arange(5*N, 6*N, dtype=np.int64)
    max_loss = Q(int(ceildiv(4*N*SCALE, u-N).sum()), N*SCALE)
    min_loss = Q(int(low[2][3*u//5-N].sum()), N*SCALE)
    lo = Q(320989, 100000)-max_loss+two[0]+three[0]
    hi = Q(351065, 100000)-min_loss-two[1]-three[1]
    print("Gains", [float(z) for z in two+three])
    assert two[0] > Q("0.0027378") and two[1] > Q("0.0007533")
    assert three[0] > Q("0.0272924") and three[1] > Q("0.0300848")
    print("Fifth-root constants", float(lo), float(hi))
    return lo, hi


def enclosure(name, low, high, digits=7):
    n = 10**digits
    print(name, int(low*n//1)/n, int(ceildiv(high*n, 1))/n)


def masses(low, high):
    # For each cell with left endpoint u=i/N use t=u-1. Upper and
    # lower tables store t*omega(t) scaled by SCALE.
    L0, H0 = 234734, 326721
    den = 100000
    L, H = Q(L0, den), Q(H0, den)
    i = np.arange(2*N, 5*N, dtype=np.int64)
    t = i-N
    o0 = low[0][t]*N//(t+1)
    o1 = ceildiv(high[0][t+1]*N, t)
    # Log(u-2) on [3,5], zero on [2,3]. Integrate 1/x with
    # outward rectangle sums. The two- and three-prime densities
    # together have numerator 1+log(u-2) on [3,5].
    j = np.arange(N, 3*N, dtype=np.int64)
    l0 = np.zeros(3*N+1, dtype=np.int64)
    l1 = np.zeros_like(l0)
    l0[N+1:] = np.cumsum(SCALE//(j+1))
    l1[N+1:] = np.cumsum(ceildiv(SCALE, j))
    s0 = (SCALE+l0[:-1])*N//(t+1)
    s1 = ceildiv((SCALE+l1[1:])*N, t)
    f0 = np.where(i >= 4*N, np.maximum(0, o0-s1), 0)
    f1 = np.where(i >= 4*N, np.maximum(0, o1-s0), 0)

    def integral(z):
        return Q(int(z.sum()), N*SCALE)

    M, Ms, Q4 = integral(o0), integral(s0), integral(f1)
    h2 = integral(SCALE*N//(t+1))
    h3 = integral(l0[:-1]*N//(t+1))
    enclosure("two", h2, integral(ceildiv(SCALE*N, t)))
    enclosure("three", h3, integral(ceildiv(l1[1:]*N, t)))
    enclosure("four", integral(f0), Q4)
    enclosure("short", Ms, integral(s1))
    enclosure("all", M, integral(o1))
    pm = integral(np.maximum(i-3*N, 0)*o0//(3*N))
    pM = integral(ceildiv(np.maximum(i+1-3*N, 0)*o1, 3*N))
    nm = integral(np.maximum(3*N-i-1, 0)*o0//(3*N))
    nM = integral(ceildiv(np.maximum(3*N-i, 0)*o1, 3*N))
    enclosure("positive", pm, pM)
    enclosure("negative", nm, nM)
    enclosure("signed test plus twins", (1+nm)*L-pM*H, (1+nM)*H-pm*L)
    enclosure("model", (1+M)*(1+nm-pM)-1, (1+integral(o1))*(1+nM-pm)-1)
    print("counts",float(L*M-H),float(L*Ms-H*(1+Q4)))
    cost = H*integral(ceildiv((6*N-i)*f1, 3*N))
    print("quartic singles",float(cost))
    # On [4,5], charge a prime or a four-prime neighbor at the
    # least-factor upper density from the other orientation.
    b = ceildiv(4*N*SCALE, t)
    for name, anchor, far in (("all",o0,1), ("short",s0,1+Q4)):
        w = ceildiv(far*10**6, 1)
        rows = np.maximum(0, L0*anchor//den-ceildiv(b*w,10**6))
        rows[i < 4*N] = 0
        pos = integral(np.maximum(i-4*N, 0)*rows//(3*N))
        signed = pos+integral(rows)/3-H*nM
        print(name, "heavy rows",float(integral(rows)), "credit",float(pos),
              "signed",float(signed))

        if name == "all":
            assert integral(rows) > Q("0.16724")
            assert pos > Q("0.03694") and signed > -Q("0.3281")
        else:
            assert integral(rows) > Q("0.11610")
            assert pos > Q("0.02585") and signed > -Q("0.3562")

    assert M > Q("1.8072636") and Ms > Q("1.7923778") and Q4 < Q("0.0148918")
    assert Q("0.3743141") < pm <= pM < Q("0.3743220")
    assert Q("0.1287631") < nm <= nM < Q("0.1287665")
    assert L*M-H > Q("0.9750") and L*Ms-H*(1+Q4) > Q("0.8914")
    assert cost < Q("0.02078")
    assert (1+nm)*L-pM*H > Q("1.4266") and (1+nM)*H-pm*L < Q("2.8093")
    assert (1+M)*(1+nm-pM)-1 > Q("1.11791")
    assert (1+integral(o1))*(1+nM-pm)-1 < Q("1.11796")

    # Product prediction for the test omitting all 4's and the 3,3 term.
    # Write a_j = integral g*s_j. On s_3 and f_4, g is nonnegative.
    def gmoment(z0, z1):
        a = integral(np.maximum(i-3*N, 0)*z0//(3*N))
        b = integral(ceildiv(np.maximum(i+1-3*N, 0)*z1, 3*N))
        return a, b

    a3, b3 = gmoment(l0[:-1]*N//(t+1), ceildiv(l1[1:]*N, t))
    a4, b4 = gmoment(f0, f1)
    # Model D_SS = M_S*(a_2+a_3) and D_33 = M_3*a_3.
    aS, bS = pm-nM-b4, pM-nm-a4
    red_lo = Ms-bS-integral(s1)*bS+h3*a3
    red_hi = integral(s1)-aS-Ms*aS+integral(ceildiv(l1[1:]*N, t))*b3
    enclosure("model for semiprime test", red_lo, red_hi)
    assert aS > 0 and Q("1.19596") < red_lo <= red_hi < Q("1.19604")

    # Conditional check only. Assume level 17/20 for both anchor types.
    index = 17*N//4
    L85 = 5*Q(int(low[2][index]), SCALE)
    H85 = 5*Q(int(high[1][index]), SCALE)
    print("At level 0.85", float(L85), float(H85), float((1+nm)*L85-pM*H85))
    assert L85 > Q("2.77415") and H85 < Q("2.84106")
    assert (1+nm)*L85-pM*H85 > Q("2.0678")


if __name__ == "__main__":
    low, high = delay(False), delay(True)
    lower, upper = fifth_cutoff(low, high)
    assert lower > Q("2.347345") and upper < Q("3.267205")
    masses(low, high)
