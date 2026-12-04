"""Table 1 of the paper (eliminations per row of M_11 for every manipulated J).

Part 1 searches for a row formula `1 + ((J * (c + a) + b) mod 11)`, with or without one
excluded column, that reproduces the table as it was printed up to the revision of July 2026.
Result: that table is reproduced by `1 + ((J * (c - 2)) mod 11)` with one column that is 1
modulo 11 left out, and not by the formula `R(c) = 1 + ((J * c) mod 11)` of the paper.

Part 2 prints the table that the formula of the paper gives.  This is the table in the
revision of December 2026."""
from math import gcd

paper = [
    [4, 4, 4, 4, 4, 4, 4, 4, 4, 4],
    [4, 5, 6, 3, 5, 5, 4, 4, 3, 4],
    [5, 4, 4, 5, 4, 6, 3, 3, 4, 5],
    [3, 4, 4, 5, 3, 5, 5, 4, 6, 4],
    [6, 5, 3, 4, 3, 4, 4, 5, 5, 4],
    [3, 4, 5, 6, 4, 4, 4, 5, 3, 5],
    [5, 3, 5, 4, 4, 4, 6, 5, 4, 3],
    [4, 5, 5, 4, 4, 3, 4, 3, 5, 6],
    [4, 6, 4, 5, 5, 3, 5, 4, 4, 3],
    [5, 4, 3, 3, 6, 4, 5, 4, 4, 5],
    [4, 3, 4, 4, 5, 5, 3, 6, 5, 4],
]
p, W = 11, 210
cols = [c for c in range(1, W + 1) if gcd(c, W) == 1]

found = 0
for excl in [None] + cols:
    cs = [c for c in cols if c != excl]
    for a in range(p):  # shift of column
        for b in range(p):  # shift after multiplication
            for inv in (False, True):
                ok = True
                for J in range(1, p):
                    Jm = pow(J, -1, p) if inv else J
                    cnt = [0] * p
                    for c in cs:
                        cnt[(Jm * (c + a) + b) % p] += 1
                    if any(cnt[r] != paper[r][J - 1] for r in range(p)):
                        ok = False
                        break
                if ok:
                    found += 1
                    print("match: exclude", excl, "row = 1 + ((%s * (c + %d) + %d) mod 11)" % ("J^-1" if inv else "J", a, b))
print("matches:", found)

# Direct definition: with manipulated J, the eliminator hits column c in the row r
# with (r - 1) = J * c (mod p); the real sieve has J = -W^{-1}.
# Alternative reading: manipulate J, keep the eliminator passing through index p_n
# (row 1, column 11) -> (r - 1) = J * (c - 11).

# Part 2: the table of the formula R(c) = 1 + ((J * c) mod 11).
table = [[sum(1 for c in cols if 1 + (J * c) % p == r) for J in range(1, p)] for r in range(1, p + 1)]
assert all(sum(row[j] for row in table) == len(cols) == 48 for j in range(p - 1))
assert [row[9] for row in table] == [5, 4, 4, 5, 3, 6, 3, 5, 4, 4, 5]  # Lean: table_M11
print("table of R(c) = 1 + ((J * c) mod 11); columns J = 1..10, rows 1..11:")
for r, row in enumerate(table, 1):
    print("%3d  " % r + " ".join(str(v) for v in row))
