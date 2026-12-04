# Numerical check of the statement "the mean of J_p / p over the first n primes tends to
# 1/2".  It was equation (15) of the paper until it was removed in December 2026.
import numpy as np

def primes_upto(m):
    s = np.ones(m + 1, dtype=bool); s[:2] = False
    for i in range(2, int(m ** 0.5) + 1):
        if s[i]:
            s[i * i::i] = False
    return np.nonzero(s)[0].astype(np.int64)

N = 20000
ps = primes_upto(300000)[:N]
assert len(ps) == N
r = np.ones(N, dtype=np.int64)          # r[j] = (p_1 ... p_i) mod p_j
W = np.zeros(N, dtype=np.int64)         # W[j] = p_{j-1}# mod p_j   (0-based j)
W[0] = 1
for i in range(N - 1):
    r[i + 1:] = (r[i + 1:] * ps[i]) % ps[i + 1:]
    W[i + 1] = r[i + 1]
J = np.array([pow(int(-w) % int(p), -1, int(p)) for w, p in zip(W, ps)], dtype=np.float64)
print("first J:", [int(x) for x in J[:8]])
frac = J / ps
for n in (10, 100, 1000, 5000, 10000, 20000):
    print(n, int(ps[n - 1]), round(float(frac[:n].mean()), 5))
