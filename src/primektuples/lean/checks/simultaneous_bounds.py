"""Outward bounds in SIMULTANEOUS_FACTORS.md. Python and NumPy."""
from fractions import Fraction as Q

import numpy as np

from largest_prime_bound import N, SCALE, ceildiv, delay


def sieve_gains(low, high, n=4320, *, band=(6, 12)):
    """Third Buchstab step, on complete cubes with denominator n."""
    assert n % 72 == 0 and n <= 4320
    _, F0, f0 = low
    _, F1, f1 = high
    total_l = total_u = 0

    # Level units are 40*n, so all affine expressions below are exact.
    def theta(z):
        return np.minimum(20*(n+z), 40*n-60*z)

    def theta_low(z):
        return np.minimum(theta(z), theta(z+2))

    assert band in ((6, 12), (5, 6))
    assert n % band[0] == 0 and n % band[1] == 0
    for i in range(n//band[1], n//band[0]):
        j, k = np.indices((i-n//18, i-n//24), dtype=np.int64)
        j, k = j.ravel()+n//18, k.ravel()+n//24
        mask = k < j
        j, k = j[mask], k[mask]
        if j.size == 0:
            continue
        t = i+j
        extra = np.minimum(theta(t+k), theta(t+k+3))
        # Cases (ii) and (iii), with a strict margin at the upper face.
        h = theta_low(i+k)
        extra = np.maximum(extra, np.where(h > 40*(i+2*j+k+4), h, 0))
        h = theta_low(j+k)
        extra = np.maximum(extra, np.where(h > 40*(2*i+j+k+4), h, 0))
        # Case (iv) when improvement over the first-prime level is possible.
        # The second term is redundant below a=1/6. Above it we
        # must also check twice the second exponent against 1-level.
        extra = np.maximum(extra, np.minimum(25*n-15*(k+1), 40*n-80*(j+1)))
        k_lo = np.maximum(20*(n+i), theta_low(t))
        k_hi = np.maximum(20*(n+i+1), np.minimum(20*(n+t+2), 40*n-60*t))

        def gain(old, allow, g0, g1, lower):
            active = (extra > old) & allow
            top = extra[active]
            bot = old[active]
            r = k[active]
            numer = 40*t[active]
            # Worst exponents are t and r at the lower corner.
            if lower:
                s = ceildiv(N*(bot-numer), 40*r)-N
                z = N*(top-numer)//(40*r)-N
                diff = g0[s]-g1[z]
            else:
                s = N*(top-numer)//(40*r)-N
                z = ceildiv(N*(bot-numer), 40*r)-N
                diff = g0[s]-g1[z]
            assert np.all((s >= N) & (s <= 12*N) & (z >= N) & (z <= 12*N))
            den = (i+1)*(j[active]+1)*r*r
            # The summands are scaled by SCALE. Each row is safe in int64.
            return int((np.maximum(diff, 0)*n//den).sum())

        total_l += gain(k_hi, k_lo > 40*(i+3*j+4), F0, F1, True)
        upper = np.maximum.reduce((k_hi, np.full_like(j, 24*n), 40*(t+3*k+5)))
        total_u += gain(upper, True, f0, f1, False)
    return Q(total_l, SCALE), Q(total_u, SCALE)


def isolated_pivot(W1):
    """Right endpoint for the weight, upper endpoints for the densities."""
    total = 0
    start, switch = 63*N//20, 71*N//20
    for i in range(start, 6*N):
        if i < switch:
            top = ceildiv(10*int(W1[i+1-N])*N, 3*(i-N))
        elif i < 4*N:
            top = ceildiv(4*N*SCALE, 2*i-5*N)
        else:
            top = ceildiv(4*N*SCALE, i-N)
        total += top*(i+1-start)
    return Q(total, 3*N*N*SCALE)


def isolated_lower(W1, f0):
    """Correction terms on the two sides of the pivot u=17/5."""
    at = 17*N//5
    cost = sum(ceildiv(10*int(W1[i+1-N])*N, 3*(i-N))*(at-i)
               for i in range(2*N, at))
    credit = sum(int(f0[3*i//5-N])*(i-at) for i in range(5*N, 6*N))
    return Q(cost-credit, 3*N*N*SCALE)


def triangle(W0, f0):
    """Lower sums over 5 <= v <= 6, 2 <= u < v, in linear time."""
    mass = moment = count = score = 0
    for j in range(2*N, 6*N):
        if j >= 5*N:
            # At this stage the prefix contains cells i=2N,...,j-1.
            h = int(f0[3*j//5-N])
            count += h*mass
            score += h*(moment+(j-6*N)*mass)
        density = int(W0[j-N])*N//(j+1-N)
        mass += density
        moment += j*density
    return (Q(2*count, N*N*SCALE**2), Q(2*score, 6*N**3*SCALE**2),
            Q(mass, N*SCALE))


def triangle_gain(W0, f0, f1, n=2000):
    """Improvement from putting q in its own modulus group."""
    assert N % n == 0 and n % 5 == 0 and n <= 2000
    count = score = narrow = semi = above = 0
    # Values rounded down to 10^(-8) keep all products in int64.
    unit = 10**8
    for j in range(24*n//5, 6*n):
        i = np.arange(4*n, j, dtype=np.int64)
        ind = (i-n)*(N//n)
        density = (W0[ind]*N//(ind+N//n))//(SCALE//unit)
        new = N*j*(5*i-8*n)//(8*i*n)
        old = ceildiv(3*N*(j+1), 5*n)-N
        gain = np.maximum(0, f0[new]-f1[old])//(SCALE//unit)
        w = (gain*density)//unit
        count += int(w.sum())
        score += int(((i+j-6*n)*w).sum())
        if j < 5*n:
            narrow += int(w.sum())
            above += int(((i+j-6*n)*w).sum())
            # Replace the rough cofactor by a prime cofactor on the p side.
            semi += int((gain*n//(i+1-n)).sum())
    den = unit*n*n
    return (Q(2*count, den), Q(2*score, 6*n*den),
            Q(2*narrow, den), Q(2*semi, den), Q(2*above, 6*n*den))


def certify():
    low, high = delay(False), delay(True)
    gain_l, gain_u = sieve_gains(low, high)
    # The two original enclosures are checked in largest_prime_bound.py.
    h_low = Q(31758345, 10**7)+gain_l
    h_high = Q(35317801, 10**7)-gain_u
    K = isolated_pivot(high[0])
    count, score, all_mass = triangle(low[0], low[2])
    dc, ds, narrow, semi, above = triangle_gain(low[0], low[2], high[2])
    cost = isolated_lower(high[0], low[2])
    small = Q(sum(ceildiv(4*(6*N-i)*SCALE, 3*(i-N)) for i in range(5*N, 6*N)),
              N*SCALE)
    print("Gains", float(gain_l), float(gain_u))
    print("Sieve endpoints", float(h_low), float(h_high))
    print("Pivot upper", float(K))
    print("Triangle lower", float(count), float(score))
    print("Improved triangle lower", float(count+dc), float(score+ds))
    print("Triangle through fifth root", float(score+ds-above))
    print("Opposite pivot cost and single-hit upper", float(cost), float(small))
    print("Fifth-root strip, then with r prime", float(narrow), float(semi))
    print("Composite mass lower", float(all_mass))
    assert h_low > Q(320989, 100000) and h_high < Q(351065, 100000)
    assert K < Q(13973, 10000)
    assert count > Q(920, 1000) and score > Q(519, 1000)
    assert count+dc > Q(9519, 10000) and score+ds > Q(5434, 10000)
    assert narrow > Q(254, 100000) and semi > Q(119, 100000)
    assert cost < Q(6255, 10000) and small < Q(1543, 10000)
    assert score+ds-above > Q(5418, 10000)
    assert all_mass > Q(23687, 10000)

    lo, hi = Q(320989, 100000), Q(351065, 100000)
    neg, pos = Q(8422157, 10**7), Q(1287665, 10**7)
    assert neg*lo-pos*hi > Q(22513, 10000)
    assert Q(11287631, 10**7)*lo-Q(8422263, 10**7)*hi > Q(6664, 10000)
    assert Q(23687, 10000)*lo-hi > Q(40926, 10000)
    assert Q(40926, 10000) > 2*Q(5828, 10000)*hi
    assert Q(8422263, 10**7)*hi-Q(1287631, 10**7)*lo < Q(25435, 10000)
    assert Q(831, 1000)*lo-Q(195, 1000)*Q(6255, 10000)-Q(25435, 10000) > Q(19, 10000)


if __name__ == "__main__":
    certify()
