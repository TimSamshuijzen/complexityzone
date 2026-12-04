"""Compare actual counts in the windows [p_n^2, p_{n+1}^2) with the paper's
expected counts A_{k,p_n} (equations (10) and (12)), for k = 1 (primes) and
k = 2 (twin primes)."""
import math
import sys

LIMIT = int(sys.argv[1]) if len(sys.argv) > 1 else 10**8
sieve = bytearray([1]) * (LIMIT + 3)
sieve[0] = sieve[1] = 0
for i in range(2, int(LIMIT**0.5) + 2):
    if sieve[i]:
        sieve[i * i :: i] = bytearray(len(sieve[i * i :: i]))

primes = [i for i in range(2, int(LIMIT**0.5) + 2) if sieve[i]]

gamma = 0.5772156649015329
print("e^gamma / 2      =", math.exp(gamma) / 2)
print("(e^gamma / 2)^2  =", (math.exp(gamma) / 2) ** 2)

rho1 = 1.0  # prod (1 - 1/p), p <= p_n
rho2 = 1.0  # (1/2) prod_{3 <= p <= p_n} (1 - 2/p)
tot_a1 = tot_e1 = tot_a2 = tot_e2 = 0.0
empty_twin_windows = []
checkpoints = [10**k for k in range(3, 12)]
ci = 0
print("%12s %10s %12s %8s | %10s %12s %8s" % ("x=p_n^2", "pi(x)", "sum A_1", "ratio", "pi_2(x)", "sum A_2", "ratio"))
for n in range(len(primes) - 1):
    p, q = primes[n], primes[n + 1]
    if q * q > LIMIT:
        break
    rho1 *= 1 - 1 / p
    rho2 = 0.5 if p == 2 else rho2 * (1 - 2 / p)
    lo, hi = p * p, q * q
    a1 = sum(sieve[lo:hi])
    # twin primes (a, a + 2) whose larger member a + 2 lies in [lo, hi)
    a2 = sum(1 for a in range(lo - 2, hi - 2) if sieve[a] and sieve[a + 2])
    e1 = (hi - lo) * rho1
    e2 = (hi - lo) * rho2
    tot_a1 += a1
    tot_e1 += e1
    tot_a2 += a2
    tot_e2 += e2
    if a2 == 0:
        empty_twin_windows.append((p, q))
    while ci < len(checkpoints) and hi >= checkpoints[ci]:
        print(
            "%12d %10d %12.1f %8.4f | %10d %12.1f %8.4f"
            % (hi, tot_a1, tot_e1, tot_a1 / tot_e1, tot_a2, tot_e2, tot_a2 / tot_e2)
        )
        ci += 1
print("final x = %d" % hi)
print(
    "%12d %10d %12.1f %8.4f | %10d %12.1f %8.4f"
    % (hi, tot_a1, tot_e1, tot_a1 / tot_e1, tot_a2, tot_e2, tot_a2 / tot_e2)
)
print("windows [p^2, q^2) without a twin prime:", empty_twin_windows)
