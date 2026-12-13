"""Prime-square Kloosterman rectangles and exact critical lift counts.

Run python -B checks/prime_squares.py from the Lean directory.
"""
from collections import Counter
import csv
from math import isqrt
import sys

from kloosterman_boxes import fourth, units


def corners(rectangles):
    return [(x, y) for a, b, c, d in rectangles for x in (a, b) for y in (c, d)]


def signed_sums(terms, modulus, p):
    """Count all signs, keeping repeated terms independent."""
    counts = Counter({(0, 0): 1})
    for r, d in terms:
        new = Counter()
        for (s, t), n in counts.items():
            for sign in (-1, 1):
                new[(s+sign*r) % modulus, (t+sign*d) % p] += n
        counts = new
    return counts


def zero_sums(terms, modulus, p):
    mid = len(terms)//2
    left = signed_sums(terms[:mid], modulus, p)
    right = signed_sums(terms[mid:], modulus, p)
    return sum(n*right[-s % modulus, -t % p] for (s, t), n in left.items())


def lift_counts(p, pairs):
    """Return E, L and the exact sum over unit coefficient pairs for odd p."""
    q = p*p
    roots = {r*r % q: r for r in units(q)}
    other = next(a for a in range(2, p) if a not in roots)
    critical = full = 0
    for c in (1, other):
        for t in range(1, p):
            terms = []
            for x, y in pairs:
                r = roots.get(c*(x+t*y) % q)
                if r is None:
                    break
                terms.append((r, c*y*pow(2*r, -1, p) % p))
            else:
                critical += zero_sums(terms, p, p)
                full += zero_sums(terms, q, p)
    return critical, full, p*p*(p*full-critical)//2


def complete_lifts(p, residues):
    """Fourth moment on complete fibres above a nonempty residue set mod p."""
    rows = {r % p for r in residues}
    total = 0
    squares = {i*i % p for i in range(1, p)}
    other = next(a for a in range(2, p) if a not in squares)
    for c in (1, other):
        for t in range(1, p):
            count = sum(c*(x+t*y) % p in squares for x in rows for y in rows)
            total += count**4
    return 8*p*p*(p-1)*total/len(rows)**16


def profile(p):
    P = isqrt(p)+1
    total = fourth(p*p, P)
    return [p, P, f"{total/p**2:.10f}", f"{total/p**2.5:.10f}"]


if __name__ == "__main__":
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(["p", "P", "fourth_over_p2", "fourth_over_p2_5"])
    for prime in (7, 11, 13, 17, 19, 23, 29, 31, 37):
        writer.writerow(profile(prime))
