# Numerical illustration of Legendre.lean and Tests.lean.
#
# For the bitstring S_{p_n} and a pattern H, take an interval with the length of the paper's
# window, L = p_{n+1}^2 - p_n^2, and let it take every position y of the period p_n#.
#
#   mean      the mean number of candidate tuples over all positions; it is exactly
#             L * rho = A_{k,p_n}                         (sum_intervalCount_period)
#   min, max  the smallest and the largest number over all positions
#   window    the number at the one position that the paper needs (between p_n^2 and
#             p_{n+1}^2)
#   bound     2 * prod (1 + nu_p(H)), the proved bound on |count - mean| at every position
#                                                         (intervalCount_bound)
#   empty     the number of candidate tuples that start in [2, p_{n+1} - w); it is always 0
#                                                         (intervalCount_before_next_prime)
#   expected  the expected number in that empty stretch; it tends to infinity
#                                                         (expected_before_next_prime_tendsto)
#
# Usage: python intervals.py

from math import prod

PRIMES = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29]


def table(H, name, n_max):
    w = max(H)
    print(name, "H =", H)
    print("  n  p_n      L      mean   min   max  window     bound   empty  expected")
    for n in range(2, n_max + 1):
        ps = PRIMES[:n]
        p, q = PRIMES[n - 1], PRIMES[n]
        P = prod(ps)
        coprime = bytearray([1]) * (2 * P + w + 1)
        for r in ps:
            coprime[0::r] = bytes(len(coprime[0::r]))
        cand = bytearray(coprime[: 2 * P])
        for h in H:
            if h:
                seg = coprime[h : h + 2 * P]
                cand = bytes(a & b for a, b in zip(cand, seg))
        pre = [0] * (2 * P + 1)
        s = 0
        for i in range(2 * P):
            s += cand[i]
            pre[i + 1] = s
        per_period = pre[P]
        nu = [len({h % r for h in H}) for r in ps]
        assert per_period == prod(r - v for r, v in zip(ps, nu))
        rho = per_period / P
        L = q * q - p * p
        if L > P:
            continue
        counts = [pre[y + L] - pre[y] for y in range(P)]
        assert sum(counts) == L * per_period
        y0 = max(p * p - w, 2)
        window = pre[q * q - w] - pre[y0]
        bound = 2 * prod(1 + v for v in nu)
        assert all(abs(c - L * rho) <= bound for c in counts)
        empty = pre[max(q - w, 2)] - pre[2]
        expected = max(q - w - 2, 0) * rho
        print(
            f" {n:2d} {p:4d} {L:6d} {L * rho:9.2f} {min(counts):5d} {max(counts):5d} "
            f"{window:7d} {bound:9d} {empty:7d} {expected:9.2f}"
        )
    print()


table([0], "primes", 8)
table([0, 2], "twin primes", 8)
table([0, 2, 6, 8], "prime quadruplets", 8)
