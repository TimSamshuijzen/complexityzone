"""Integer enclosures for INVERSE_PROJECTION.md. No SciPy or floating quadrature."""
from array import array
from fractions import Fraction as Q
from math import ceil, factorial

SCALE = 10**15
C_LO = 561459483560000


def verify_constant():
    # Alternating Euler--Maclaurin bounds for H_N - log(N) - gamma.
    n = 1000
    a = sum(Q(1, k) for k in range(1, n+1)) - Q(1, 2*n) + Q(1, 12*n*n)
    b = a - Q(1, 120*n**4)

    def series(x, k):
        return sum((-x)**j / factorial(j) for j in range(k+1))

    lo, hi = n * series(a, 55), n * series(b, 56)
    assert Q(C_LO, SCALE) < lo < hi < Q(56145948357, 10**11)
    target = Q(96530059, 10**8)
    assert Q(127, 10**11) < 2*lo-lo**2/2-target
    assert 2*hi-hi**2/2-target < Q(13, 10**10)


def tables(n):
    # At index i the argument is i/n. Each step uses the upper numerator
    # at the right edge of the delayed interval and the left denominator.
    W = array("q", [SCALE]) * (2*n+1)
    A = array("q", [2*SCALE]) * (3*n+1)
    D = array("q", [0]) * (2*n+1)
    for i in range(2*n, 19*n):
        j = i-n
        W.append(W[i] + (W[j+1] + j-1)//j)
        if i < 12*n+1:
            D.append(D[i] + (A[j+1] + j-1)//j)
            if i >= 3*n:
                A.append(A[i] + (D[j+1] + j-1)//j)
    return W, A


def bound(n, W, A, v, fallback=False):
    assert (n*v).denominator == 1 and 5 <= v <= 10
    cut = int(n*v)
    total = 0
    for i in range(2*n, 20*n):
        k = max(i, cut)
        j = k//2 if fallback and i < 3*n else 3*k//5
        diff = n*A[j+1] - j*C_LO
        assert diff >= 0
        den = j*(i-n)*SCALE
        total += (2*i*W[i+1-n]*diff + den-1)//den
    tail = Q(100, 9) * Q(12, 11*factorial(11))
    return Q(total, n*SCALE) + tail


if __name__ == "__main__":
    verify_constant()
    N = 100_000
    W, A = tables(N)
    for v, fallback, limit in [(6, True, 9630127), (Q(57, 10), False, 9486237),
                               (6, False, 7067585), (8, False, 675139)]:
        upper = bound(N, W, A, v, fallback)
        print(f"v={v} fallback={fallback} upper <= 0.{ceil(upper*10**7):07d}")
        assert upper <= Q(limit, 10**7)
