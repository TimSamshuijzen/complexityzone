"""Integer enclosures for LARGEST_PRIME.md. Run with Python and NumPy."""
from fractions import Fraction as Q

import numpy as np

# Delay equations at spacing 1/N. All tables are int64, scaled by SCALE.
# Largest products are below 12 * N * 8 * SCALE. Partial sums in the
# one-dimensional integrals use at most 6*N terms of size <= 2*SCALE.
N = 100_000
SCALE = 10**11


def ceildiv(x, y):
    return -((-x)//y)


def delay(upper):
    """Enclose t omega(t), c s F(s), c s f(s)."""
    W = np.full(5*N+1, SCALE, dtype=np.int64)
    A = np.full(12*N+1, 2*SCALE, dtype=np.int64)
    D = np.zeros(12*N+1, dtype=np.int64)
    take = ceildiv if upper else np.floor_divide
    for k in range(2, 12):
        j = np.arange((k-1)*N, k*N, dtype=np.int64)
        section = slice(k*N+1, (k+1)*N+1)
        # Increasing delayed numerator and increasing denominator.
        def extend(dest, source):
            steps = take(source[j+int(upper)], j+int(not upper))
            dest[section] = dest[k*N] + np.cumsum(steps)

        if k < 5:
            extend(W, W)
        extend(D, A)
        if k >= 3:
            extend(A, D)
    s = np.arange(12*N+1, dtype=np.int64)
    s[0] = 1  # Index 0 is unused.
    return W, take(A*N, s), take(D*N, s)


def masses(W, upper):
    """Integrate the positive and negative parts of the limiting weight."""
    take = ceildiv if upper else np.floor_divide
    u = np.arange(2*N, 3*N, dtype=np.int64)+int(not upper)
    pos = take((3*N-u)*SCALE, 3*(u-N))
    u = np.arange(3*N, 6*N, dtype=np.int64)+int(upper)
    neg = take((u-3*N)*W[u-N], 3*(u-N))
    return 1+Q(int(pos.sum()), N*SCALE), Q(int(neg.sum()), N*SCALE)


def improvement(f_lo, f_hi, F_lo, F_hi, grid, *, band=(6, 12)):
    """Lower sums for both gains. Omit cells touching the diagonal."""
    g = grid
    lower = upper = 0
    assert 1 <= g <= 4000
    assert band in ((6, 12), (5, 6))
    for i in range(band[0]*g, band[1]*g):
        j = np.arange(i+1, 18*g, dtype=np.int64)
        # u=i/g and v=j/g at the lower left. t is the parameter
        # from combining the two largest primes. Use its floor.
        left = np.minimum(N*(j*(i-g)-g*i)//(2*g*i),
                          N*(j*(2*i-5*g)-5*g*i)//(2*g*i))
        # The two original parameters at the upper right, rounded up.
        I, J = i+1, j+1
        right_l = ceildiv(N*J*(I-g), 2*g*I)-N
        right_u = ceildiv(N*J*(3*I-5*g), 5*g*I)-N
        # The gain is zero where the new parameter cannot improve the old.
        left = np.maximum(left, N)
        low = np.maximum(f_lo[left]-f_hi[right_l], 0)
        high = np.maximum(F_lo[right_u]-F_hi[left], 0)
        # Area 1/g^2, lower bound g/I on 1/u. Cast each row sum to
        # a Python integer before accumulating over i.
        lower += int(low.sum())*g//I
        upper += int(high.sum())*g//I
    return Q(lower, g*g*SCALE), Q(upper, g*g*SCALE)


def certify(grid):
    W0, F0, f0 = delay(False)
    W1, F1, f1 = delay(True)
    p0, m0 = masses(W0, False)
    p1, m1 = masses(W1, True)
    assert Q(11287631, 10**7) < p0 <= p1 < Q(11287665, 10**7)
    assert Q(8422157, 10**7) < m0 <= m1 < Q(8422263, 10**7)
    gain_l, gain_u = improvement(f0, f1, F0, F1, grid)
    # F is decreasing. Evaluate the left endpoint at (u-1)/2.
    indices = np.arange(5*N, 11*N, dtype=np.int64)//2
    base_l = 12*Q(int(f0[6*N]), SCALE)-Q(int(F1[indices].sum()), N*SCALE)
    base_u = 6*Q(int(F1[18*N//5]), SCALE)
    lo, hi = base_l+gain_l, base_u-gain_u

    def show(label, x, y):
        print(f"{label} in [{int(x*10**7)/10**7:.7f}, {ceildiv(y*10**7,1)/10**7:.7f}]")

    show("positive mass", p0, p1)
    show("negative mass", m0, m1)
    show("sieve constants", lo, hi)
    bottom, top = p0*lo-m1*hi, p1*hi-m0*lo
    show("signed combination", bottom, top)
    assert Q(6102, 10000) < bottom <= top < Q(13119, 10000)
    print("gains greater than", int(gain_l*10**7)/10**7, int(gain_u*10**7)/10**7)
    assert gain_l > Q(727020, 10**7) and gain_u > Q(141716, 10**7)
    assert lo > Q(31758345, 10**7) and hi < Q(35317801, 10**7)


if __name__ == "__main__":
    certify(600)
