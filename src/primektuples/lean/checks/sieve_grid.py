"""Regenerate and compare the integer certificate in PairTable.lean.

Run with --emit to print the two packed Lean columns. Lean verifies the
inequalities independently. No accuracy assumption on this script enters
the proof.
"""

import argparse
from pathlib import Path

M = 60
J = 14 * M
D = 10**10
BOUNDARY = 20_000
CAP = 32_000
TABLE = Path(__file__).resolve().parents[1] / "transfer/TupleTransfer/PairTable.lean"


def cost(j, deeper, opposite):
    """Least integer v satisfying validCost's main inequality at j."""
    num = (D + 1) * (deeper + opposite) * (j + 1)**2
    den = D * j**2
    return (num + den - 1) // den - opposite


def certificate():
    lo = [D] * (2 * M) + [0] * (J - 2 * M) + [BOUNDARY]
    hi = lo.copy()
    for _ in range(500):
        old = lo.copy(), hi.copy()
        for j in range(J - 1, 2 * M - 1, -1):
            hi[j] = cost(j, hi[j + 1], lo[j - M])
            lo[j] = D if j < 3 * M else min(D, cost(j, lo[j + 1], hi[j - M]))
        if (lo, hi) == old:
            if max(lo[J - M], hi[J - M]) > CAP or CAP * J**8 > 3 * BOUNDARY * (J - M)**8:
                raise ValueError("the boundary does not close")
            return lo, hi
    raise ValueError("the integer iteration did not stabilize")


def packed(name, column, width):
    """Ten values per line. The units digit belongs to the lowest index."""
    if max(column) >= 10**width:
        raise ValueError("insufficient decimal width")
    terms = []
    for j in range(2 * M, J + 1, 10):
        block = sum(v * 10**(i * width) for i, v in enumerate(column[j:j + 10]))
        terms.append(f"  {block} * 10^{width * (j - 2 * M)}")
    return f"private def {name}Data : ℕ :=\n" + " +\n".join(terms)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--emit", action="store_true", help="print the Lean data declarations")
    args = parser.parse_args()
    lo, hi = certificate()
    columns = packed("lo", lo, 11), packed("hi", hi, 12)
    if args.emit:
        print(*columns, sep="\n\n")
        return
    source = TABLE.read_text(encoding="utf-8")
    if any(column + "\n\n" not in source for column in columns):
        raise SystemExit("Generated columns differ from PairTable.lean")
    print(f"Matched {J - 2 * M} rows and the boundary row.")
    for j in (120, 293, 299, J - M, J):
        print(f"j={j:3d}   lower error={lo[j]}/{D}   upper error={hi[j]}/{D}")


if __name__ == "__main__":
    main()
