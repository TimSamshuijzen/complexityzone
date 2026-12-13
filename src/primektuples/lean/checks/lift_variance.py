"""Fourth moment on p lifts. Run python -B checks/lift_variance.py."""
import csv
from math import gcd, isqrt
import sys

import numpy as np

from survival import primes_through


def profile(p, M=1080):
    """Use all unit denominators, then only prime unit denominators."""
    q = M*p
    A, K = isqrt(q), isqrt(isqrt(isqrt(q)))
    primes = set(primes_through(2*A))
    for sample in ("unit", "prime"):
        d = [v for v in range(A+1, 2*A+1)
             if gcd(v, q) == 1 and (sample == "unit" or v in primes)]
        if not d:
            continue
        z = np.zeros(q, dtype=np.int64)
        for v in d:
            t = pow(v, -1, q)
            for k in range(K+1, 2*K+1):
                z[k*t % q] += 1
        # The circular convolution N counts sums of two fractions.
        f = np.fft.fft(z)
        n = np.fft.ifft(f*f)
        N = np.rint(n.real)
        if abs(N-n).max() > 1e-5 or N.sum() != (K*len(d))**2:
            raise ArithmeticError("pair histogram")
        lifts = N.reshape(p, M)
        variance = ((lifts-lifts.mean(axis=0))**2).sum()
        energy = abs(f)**4
        complete = energy.sum()
        removed = energy[::p].sum()
        after = complete-removed
        if not np.isclose(after/q, variance, rtol=1e-10):
            raise ArithmeticError("row-prime subtraction")
        yield [p, q, sample, A, len(d), K, int(N.sum()),
               f"{energy[0]/complete:.10f}", f"{removed/complete:.10f}",
               f"{variance:.8f}", f"{variance/q**1.5:.10f}"]


if __name__ == "__main__":
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(["p", "q", "sample", "A", "d_count", "K", "ordered_pairs",
                     "zero_share", "removed_share", "variance", "variance_over_q_1p5"])
    for p in (13, 31, 61, 127, 257, 509):
        writer.writerows(profile(p))
