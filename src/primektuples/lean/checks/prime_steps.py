"""Prime separations d = 6 k l in rows of mixed pairs.

Run python -B checks/prime_steps.py from the Lean directory.
Each test uses the actual primes in the original prime-square windows.
"""
import csv
from math import log
import sys

import numpy as np
from numba import njit

from alignment import MIN_P
from determinant_lines import domains, inverse
from shared_prime import constants, ratios
from survival import primes_through


SIZES = (1, 5, 10, 20, 40, 80)


@njit
def row(p, last, h, primes, prime, single):
    """Cofactor positions in the only allowed class modulo six."""
    residue = 1 if p % 3 == h % 3 else 5
    start = p+(residue-p) % 6
    size = (last-start)//6+1
    hits = np.zeros(size)
    for t in range(size):
        hits[t] = prime[start+6*t]
    for r in primes[2:]:
        if r*r > p*last+h:
            break
        if r == p:
            continue
        first = (-(p*start+h) % r * inverse((6*p) % r, r)) % r
        for t in range(first, size, r):
            hits[t] = 0.
    mass = 0.
    for n in range(p, last+1):
        mass += 1/(log(n)*log(p*n+h))
    return start, hits, mass*single*(p-1)/(p-2)


def lags(hits):
    """All positive and zero lags, including the zero-padded edge."""
    length = 1 << (2*len(hits)-1).bit_length()
    f = np.fft.rfft(hits, length)
    return np.fft.irfft(f.real**2+f.imag**2, length)[:len(hits)]


@njit
def prime_steps(corr, primes, maxk):
    """Twice the positive-lag sum, with dilation and prime log weights."""
    answer = np.zeros(maxk)
    for k in range(1, maxk+1):
        for r in primes:
            if k*r >= len(corr):
                break
            answer[k-1] += 2*k*log(r)*corr[k*r]
    return answer


def five(hits):
    """Energy at the four primitive frequencies of denominator five."""
    return 5*sum(hits[a::5].sum()**2 for a in range(5))-hits.sum()**2


def measures(p, last, h, start, hits, W, primes, products, maxk):
    """The measured prime correlations and the two different centerings."""
    single, four, avg = products
    H = last-p+1
    n = np.arange(p, last+1, dtype=float)
    w = single*(p-1)/(p-2)/(np.log(n)*np.log(p*n+h))
    f = np.zeros(H)
    f[start-p::6] = hits
    ff = lags(f)[::6]
    zz = lags(f-w)[::6]
    local, _ = ratios(p, H, primes, four, avg)
    raw = prime_steps(ff, primes, maxk)
    residual = (ff-local*(ff-zz))/W
    adjusted = prime_steps(residual, primes, maxk)
    return raw, adjusted, 2*residual[1:].sum()


def multipliers(primes, avg, maxk):
    values = np.full(maxk, avg/6)
    for r in primes[2:]:
        if r > maxk:
            break
        values[r-1::r] *= 1+2/(r-3)
    return values


def experiment(P, side, products, pct=99, sizes=SIZES):
    h = 2-4*side
    rows = domains(P, side, pct)[0]
    rows = rows[rows[:, 0] > MIN_P]
    limit = max(P, int(rows[:, 1].max()), max(sizes))
    primes = np.array(primes_through(limit), dtype=np.int64)
    prime = np.zeros(limit+1, dtype=np.bool_)
    prime[primes] = True
    stats = np.zeros((len(sizes), 12))
    weight = variance = raw_energy = second = refined = 0.
    count = used = 0
    kappa = multipliers(primes, products[2], max(sizes))
    for p, last in rows:
        start, hits, W = row(p, last, h, primes, prime, products[0])
        if not len(hits):
            continue
        used += 1
        N = int(hits.sum())
        count += N
        weight += W
        target = (N-W)**2/W
        energy = five(hits)/W
        v5 = 5/3*target + energy - 2/3*N*N/W
        variance += target
        raw_energy += energy
        second += N*N/W
        refined += v5
        raw, centered, full = measures(p, last, h, start, hits, W, primes, products, max(sizes))
        alt = raw/W-kappa*(2*N-W)
        for i, K in enumerate(sizes):
            a = centered[:K]
            avg = a.mean()
            un = raw[:K]/W
            coeff = 5*un[4::5].sum()/K-un.mean()
            mult = a[4::5].mean() if K >= 5 else 0.
            stats[i] += [avg, abs(avg-target), un.mean(), coeff, abs(coeff-energy),
                         mult, abs(mult-v5) if K >= 5 else 0., alt[:K].mean(),
                         abs(avg-alt[:K].mean()), a[K//2:].mean(), full, abs(avg-full)]
    for K, s in zip(sizes, stats):
        values = [variance, raw_energy, second, refined, *s]
        scale = [f"{v/weight:.10f}" for v in values]
        if K < 5:
            scale[9:11] = ["", ""]
        yield [P, ("CP", "PC")[side], pct, MIN_P, used, count, f"{weight:.8f}", K, *scale]


if __name__ == "__main__":
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(["P", "side", "pct", "p_above", "rows", "hits", "weight", "K",
                     "variance", "energy5", "raw_second", "refined5", "avg", "L1",
                     "raw_avg", "contrast5", "contrast5_L1", "multiple5_avg",
                     "multiple5_L1", "alt", "centering_L1", "upper_half_avg",
                     "full", "full_L1"])
    products = constants()
    for endpoint in (1009, 3163, 9973, 31607, 100003):
        for orientation in (0, 1):
            writer.writerows(experiment(endpoint, orientation, products))
            sys.stdout.flush()
