"""Small cases: the values of J, the eliminations per row of M_11 and M_19, and the number
of candidate tuples in one period compared with `prod (p - nu_p)` and with equation (4)."""
from math import gcd, prod

primes = [2, 3, 5, 7, 11, 13, 17, 19, 23]


def primorial(n):
    return prod(primes[:n])


# --- J values: 1 + J * p_{n-1}# = 0 (mod p_n), 0 < J < p_n
for n in range(1, 8):
    p = primes[n - 1]
    W = primorial(n - 1)
    J = next(j for j in range(1, p + 1) if (1 + j * W) % p == 0)
    print("J_%d = %d" % (p, J))

# --- Table 1: eliminations per row in M_11 for manipulated J
p, W = 11, 210
cols = [c for c in range(1, W + 1) if gcd(c, W) == 1]
print("black columns:", len(cols))
for excl in (False, True):
    print("exclude c == p:", excl)
    for r in range(1, p + 1):
        row = []
        for J in range(1, p):
            cnt = sum(1 for c in cols if 1 + (J * c) % p == r and not (excl and c == p))
            row.append(cnt)
        print(r, row)

# actual eliminations per row for M_11 computed directly from indices
rows = [0] * (p + 1)
for c in cols:
    for r in range(1, p + 1):
        if (c + (r - 1) * W) % p == 0:
            rows[r] += 1
print("direct:", rows[1:])

# --- M_19 range
p, W = 19, primorial(7)
cnt = [0] * p
for c in range(1, W + 1):
    if gcd(c, W) == 1:
        cnt[c % p] += 1
print("M_19 residue counts min/max:", min(cnt), max(cnt), "avg", sum(cnt) / p)


# --- pattern counts
def count(M, H):
    return sum(1 for a in range(M) if all(gcd(a + h, M) == 1 for h in H))


def nu(H, p):
    return len({h % p for h in H})


for H in ([0], [0, 2], [0, 4], [0, 6], [0, 2, 6], [0, 2, 6, 8], [0, 4, 6, 10, 12, 16], [0, 2, 6, 8, 12]):
    for n in range(1, 6):
        M = primorial(n)
        k = len(H)
        formula = prod(q - nu(H, q) for q in primes[:n])
        paper = prod(q - k for q in primes[:n] if q > k)
        print(H, "p=%d" % primes[n - 1], "count", count(M, H), "prod(p-nu)", formula, "paper", paper)


# literal gap patterns (zeros in between)
def literal(M, d):
    return sum(
        1
        for a in range(M)
        if gcd(a, M) == 1 and gcd(a + d, M) == 1 and all(gcd(a + j, M) != 1 for j in range(1, d))
    )


for d in (2, 4, 6):
    print("literal gap", d, [literal(primorial(n), d) for n in range(1, 6)])
