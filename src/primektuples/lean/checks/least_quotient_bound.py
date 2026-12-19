"""Directed integer bounds for LEAST_QUOTIENT.md. Python 3 and NumPy."""
from fractions import Fraction as Q
import numpy as np
from largest_prime_bound import N, SCALE, ceildiv, delay
from long_cofactor_bound import log_bounds, pi_bounds


def small_band(F0, f0, F1, f1):
    # At t=(1/2-v)*200, the two sieve parameters are 12 and t.
    # Enclose the two integrals separately on i/N <= t <= (i+1)/N.
    i = np.arange(N, 12*N, dtype=np.int64)
    def integral(a, b, upper):
        take = ceildiv if upper else np.floor_divide
        j = i + int(not upper)
        k = i + int(upper)
        original = take(12*a[12*N]*(100*N+j), 200*j)
        recut = take((100*N+k)*b[j], 200*N)
        return Q(int((original-recut).sum()), N*SCALE)
    return integral(f0, F1, False), integral(F1, f0, True)


# All levels are integers in units 1/(280*g).
def theta(lo, hi, g):
    return np.minimum(140*(g+lo), 280*g-420*hi)


def level(v, w, V, W, g):
    """Lower enclosure on [v,V] x [w,W]. Reverse both for an upper bound."""
    a = 140*(g+np.maximum(v, w))
    b = theta(v+w, V+W, g)
    c = np.where(5*(V+W) <= g, 168*g, 0)
    d = np.minimum(280*(g-2*W), np.minimum(35*(5*g-3*np.minimum(V, W)),
                                          8*(20*g+3*(v+w))))
    return np.maximum(np.maximum(a, b), np.maximum(c, d))


def first(f0, f1, g=48000):
    assert g % 240 == 0 and 0 < g <= 48000
    total = 0
    j = np.arange(g//16, 5*g//24, dtype=np.int64)
    for i in range(g//5):
        d = level(i, j, i+1, j+1, g)
        a = N*(d-280*(i+1))//(280*(j+1))-N
        b = ceildiv(N*(g-i), 2*j)-N
        assert np.all((a > 0) & (b <= 12*N) & (a <= 12*N))
        diff = np.maximum(0, f0[a]-f1[b])
        total += int((10*(g-i-1)*diff//(g*(j+1)**2)).sum())
    return Q(total, 10*SCALE)


def second(F0, F1, g=3360):
    assert g % 240 == 0 and 0 < g <= 3360
    total = 0
    j, k = np.indices((5*g//24, 5*g//24), dtype=np.int64)
    use = (j >= g//16) & (k >= g//24) & (k+1 <= j)
    j, k = j[use], k[use]

    def pair(x, y):
        t = theta(x, x+2, g)
        test = np.maximum(x+2, y+1)+2*np.minimum(x+2, y+1)
        return np.where(280*test < t, t, 0)

    for i in range(g//5):
        d = level(i, j, i+1, j+1, g)
        D = level(i+1, j+1, i, j, g)
        r = np.maximum(theta(i+j+k, i+j+k+3, g),
                       np.maximum(pair(i+k, j), pair(j+k, i)))
        r = np.maximum(r, np.minimum(35*(5*g-3*(k+1)), 280*(g-2*(j+1))))
        a = ceildiv(N*(D-280*(i+j)), 280*k)-N
        b = N*(r-280*(i+j+2))//(280*(k+1))-N
        ok = (d > 280*(i+1+3*(j+1))) & (a <= 12*N) & (b <= 12*N) & (b > a) & (a >= N)
        diff = np.maximum(0, F0[a[ok]]-F1[b[ok]])
        total += int((10*(g-i-1)*diff//(g*(j[ok]+1)*(k[ok]+1)**2)).sum())
    return Q(total, 10*SCALE)


def fifth(F1, f0, pi0, pi1):
    """Signed count after imposing p*k^5 > sqrt(X), still including primes."""
    beta = Q(1000, 3501)
    a, b = log_bounds((Q(".5")-beta)/Q(".005"), 480)
    a, b = Q(int(a*10**14), 10**14), Q(int(b*10**14)+1, 10**14)
    u, v = Q(".495")-beta+a/2, Q(".495")-beta+b/2
    a, b = log_bounds(Q(5, 3), 24)
    r, s = Q(".2")+a/2, Q(".2")+b/2
    i, j = pi0**2/12-Q(1, 2), pi1**2/12-Q(1, 2)
    lo, hi = Q(5*int(f0[5*N]), SCALE), Q(5*int(F1[5*N]), SCALE)
    return (lo*(u/2+i*r)-hi*(s/2+j*v),
            hi*(v/2+j*s)-lo*(r/2+i*u))


def certify():
    _, F0, f0 = delay(False)
    _, F1, f1 = delay(True)
    # The tangent to log at 1/.57 and the bounds from LONG_COFACTOR.md.
    assert log_bounds(Q(100, 57), 24)[1] < Q(".57")
    assert 12*Q("2.1")*Q(".57") < 60*Q(".45")*Q(".548")
    pi0, pi1 = pi_bounds()
    assert Q(".32246") < pi0**2/12-Q(1, 2) < pi1**2/12-Q(1, 2) < Q(".322468")
    assert (Q(".295")-Q(1000, 3501))*(1-pi1**2/12) > Q(".001663008")
    lo, hi = small_band(F0, f0, F1, f1)
    print("small k", float(lo), float(hi), float(lo/2-Q(".322468")*hi))
    gain1, gain2 = first(f0, f1), second(F0, F1)
    loss = Q(".8")-gain1-gain2
    print("gains and upper coefficient", *map(float, (gain1, gain2, loss)))
    assert lo > Q("4.88172") and hi < Q("5.89968")
    assert Q("4.88172")/2-Q(".322468")*Q("5.89968") > Q(".5384")
    assert gain1 > Q(".07711") and gain2 > Q(".01140") and loss < Q(".7115")
    cost = Q(".249975")*Q("3.26721")/2+Q(".7115")*Q(".322468")
    assert Q(".001662954")-cost > -Q(".63614")
    low, high = fifth(F1, f0, pi0, pi1)
    assert Q(".8036") < low < high < Q(".8242")
    assert Q(".8036")-cost > Q(".1658")
    assert Q(".001663063")-Q(".8036") < -Q(".8019")
    assert Q(".001662954")-Q(".8242") > -Q(".8226")
    print("C lower constant", float(Q(".001662954")-cost))
    print("s=5 signed interval and late lower", float(low), float(high), float(low-cost))


if __name__ == "__main__":
    certify()
