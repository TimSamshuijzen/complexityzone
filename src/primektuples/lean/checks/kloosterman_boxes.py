"""Fourth powers of the Kloosterman rectangle average.

Run python -B checks/kloosterman_boxes.py from the Lean directory.
"""
from collections import Counter
import csv
from math import gcd, sqrt
import sys

import numpy as np


def units(q):
    return [t for t in range(1, q) if gcd(t, q) == 1]


def trace(q):
    """S(1,x;q)/sqrt(q) for every x, by inversion on the unit group."""
    row = np.zeros(q, dtype=complex)
    for t in units(q):
        row[t] = np.exp(2j*np.pi*pow(t, -1, q)/q)
    result = np.fft.ifft(row)*sqrt(q)
    if np.max(abs(result.imag)) > 1e-10:
        raise ArithmeticError("Kloosterman sum is not real")
    return result.real


def rectangle(matrix):
    """Average of the product around a rectangle, including repetitions."""
    gram = matrix.swapaxes(-1, -2) @ matrix / matrix.shape[-2]
    return np.mean(gram**2, axis=(-2, -1))


def fourth(q, K, block=8192):
    """Sum T(u,v)^4 over all unit slopes, in bounded memory."""
    xs = np.asarray(units(q), dtype=np.int64)
    t = np.arange(K, 2*K)
    f = trace(q)
    total = 0.
    for start in range(0, xs.size**2, block):
        i = np.arange(start, min(start+block, xs.size**2))
        a, b = xs[i//xs.size, None, None], xs[i%xs.size, None, None]
        matrix = f[(a*t[:, None]+b*t[None, :]) % q]
        total += np.sum(rectangle(matrix)**4)
    return total


def slopes(q, d, b, j, rest=1, M=1080, h=2):
    """The large y component has cofactor rest*d*b."""
    c = rest*d*b
    s = (-h*j*pow(M*c*c, -1, q)) % q
    return s*b % q, -s*d % q


def sample(q, K, M=1080, h=2):
    """Squarefree y=q, pairwise coprime d,d', positive j up to K^2."""
    ds = [d for d in range(K*K+1, 2*K*K+1) if gcd(d, q*M) == 1]
    counts = Counter()
    for d in ds:
        for b in ds:
            if gcd(d, b) == 1:
                for j in range(1, K*K+1):
                    if gcd(j, q*d*b) == 1:
                        counts[slopes(q, d, b, j, M=M, h=h)] += 1
    return counts


def profile(q, K):
    counts = sample(q, K)
    f = trace(q)
    t = np.arange(K, 2*K)
    moment = sum(n*rectangle(f[(a*t[:, None]+b*t[None, :]) % q])**4
                 for (a, b), n in counts.items())
    return [K, q, len(units(q)), f"{fourth(q, K)/q:.10f}", sum(counts.values()),
            len(counts), max(counts.values()), f"{moment/sum(counts.values()):.10f}"]


if __name__ == "__main__":
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(["K", "q", "phi", "all_fourth_over_q", "triples",
                     "distinct", "max_multiplicity", "selected_fourth_mean"])
    for K, moduli in [(3, (77, 83)), (4, (257, 259)), (5, (629, 631)), (6, (1297, 1309))]:
        for q in moduli:
            writer.writerow(profile(q, K))
