"""Local factors in the complementary divisor calculation.

Run python -B checks/local_densities.py from the Lean directory.
Finite probabilities and the bounds on the infinite product use integers.
"""
import csv
from fractions import Fraction
from math import comb, sqrt
import sys

from survival import primes_through


def local_count(p, v, n):
    """Number of (d_i,k_i) mod p**v with p | D and p**v | N."""
    q = p**v
    # Truncate valuations at v. State = (maximum, sum minus maximum).
    counts = {(0, 0): 1}
    for _ in range(n):
        nxt = {}
        for (m, j), count in counts.items():
            for t in range(v+1):
                ways = (p-1)*p**(v-t-1) if t < v else 1
                key = (max(m, t), min(v, j+min(m, t)))
                nxt[key] = nxt.get(key, 0) + count*ways
        counts = nxt
    return q**(n-1)*sum(count*p**j for (m, j), count in counts.items() if m)


def local_probability(p, v, n):
    return Fraction(local_count(p, v, n), p**(2*v*n))


def lift_weight(p, n):
    t = 1/sqrt(p)
    return (1-t)**(-n)-1-n*t


def coprime_bounds(n, cutoff, digits=20):
    """Two rational bounds with outward rounding including the omitted primes."""
    scale = 10**digits
    lo = hi = scale
    for p in primes_through(cutoff):
        a, b = (p-1)**n*(p+n), p**(n+1)
        lo = lo*a//b
        hi = (hi*a+b-1)//b
    return (Fraction(lo*max(cutoff-comb(n+1, 2), 0), scale*cutoff),
            Fraction(hi, scale))


def archive():
    for n in (4, 6):
        for p in (2, 3, 5, 7, 11, 31, 101, 1009):
            probs = [local_probability(p, v, n) for v in (1, 2, 3, 4)]
            yield [n, p, *map(str, probs), f"{float(probs[0]*p*p):.10f}",
                   f"{lift_weight(p,n)*p:.10f}"]


if __name__ == "__main__":
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(["pairs", "p", "rho1", "rho2", "rho3", "rho4",
                     "p2_rho1", "p_weight"])
    writer.writerows(archive())
    for n in (4, 6):
        lo, hi = coprime_bounds(n, 1000000)
        print(f"n={n}: {float(lo):.14g} to {float(hi):.14g}", file=sys.stderr)
