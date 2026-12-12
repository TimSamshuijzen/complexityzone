"""Binary and ternary interactions of prime hits and the local prediction.

Run python -B checks/binary_ternary.py from the Lean directory.
Use --triangles for the separate deterministic kernel experiment.
"""
import csv
from math import log, prod
import sys

from numba import njit
import numpy as np

from alignment import MIN_P
from determinant_lines import domains
from prime_steps import row
from shared_prime import constants, correlations, ratios
from survival import primes_through


PARENTS = (6, 30, 210, 900)


def allowed(k):
    count = k
    for r in primes_through(k)[2:]:
        if k % r == 0:
            count = count//r*(r-2)
    return count


def interactions(pos, k):
    """I2/a, I3/(2a), I6/(2a) before dividing by W.

    Index the six lifts by u=(t-b)/k modulo 6. The two rows
    have u even and odd, with columns in order u=0,1,2 mod 3.
    """
    cells = np.bincount(pos % (6*k), minlength=6*k).reshape(6, k)
    even, odd = cells[[0, 4, 2]], cells[[3, 1, 5]]
    diff = even-odd
    col = even+odd
    def spread(v):
        return ((v-np.roll(v, 1, axis=0))**2).sum()
    return np.array([(diff.sum(axis=0)**2).sum(), spread(col)/2, spread(diff)/2])


def project(values):
    """Project ordered positive and negative lags, supplied already doubled."""
    s, t, u, v = (values[r-1::r].sum() for r in (1, 2, 3, 6))
    return np.array([2*t-s, (3*u-s)/2, (6*v-3*u-2*t+s)/2])


def contrast(values):
    two, three, six = values
    first = (six-two)/(1.5*log(3))
    second = (six-three)/(2*log(2))
    return np.array([first, second, first-second])


def experiment(P, side, products, pct=99, parents=PARENTS):
    h = 2-4*side
    rows = domains(P, side, pct)[0]
    rows = rows[rows[:, 0] > MIN_P]
    limit = max(P, int(rows[:, 1].max()))
    primes = np.array(primes_through(limit), dtype=np.int64)
    prime = np.zeros(limit+1, dtype=np.bool_)
    prime[primes] = True
    single, four, avg = products
    stats = np.zeros((len(parents), 23))
    mass = 0.
    count = 0
    for p, last in rows:
        _, hits, W = row(p, last, h, primes, prime, single)
        pos = np.flatnonzero(hits)
        count += len(pos)
        mass += W
        n = np.arange(p, last+1, dtype=float)
        w = single*(p-1)/(p-2)/(np.log(n)*np.log(p*n+h))
        local, unit = ratios(p, len(w), primes, four, avg)
        corr = 2*correlations(w)/W
        obs = corr*local[1:]
        uni = corr*unit[1:]
        for i, k in enumerate(parents):
            j = interactions(pos, k)/W
            diag = len(pos)/W
            off = j-diag
            model = project(obs[k-1::k])
            mean = project(uni[k-1::k])
            residual = off[2]-model[2]
            stats[i] += [diag, *j, *off, *model, *mean, *contrast(off), *contrast(model),
                         contrast(mean)[2], residual, abs(residual), abs(model[2]-mean[2])]
    for k, s in zip(parents, stats):
        vals = s/len(rows)
        yield [P, ("CP", "PC")[side], pct, MIN_P, len(rows), count, f"{mass:.8f}",
               k, allowed(k), *(f"{v:.10f}" for v in vals),
               f"{2*allowed(k)*s[3]/mass:.10f}"]


@njit
def unit_factors(size, primes, k):
    factors = np.ones(size+1)
    for r in primes[2:]:
        if k % r == 0:
            continue
        for i in range(r, size+1, r):
            factors[i] *= 1+2/(r-3)
    return factors


def triangles(k, products, exponents=(2, 3, 4, 5, 6, 7)):
    """H=6*k*x, without primes in the row index or in the hit count."""
    single, _, avg = products
    size = 10**max(exponents)
    primes = np.array(primes_through(max(k, size)), dtype=np.int64)
    factors = unit_factors(size, primes, k)
    base = avg*prod(1+2/(r-3) for r in primes if 5 <= r <= k and k % r == 0)
    for m in exponents:
        x = 10**m
        kernel = (1-np.arange(1, x+1)/x)*factors[1:x+1]
        j = project(2*base*kernel)
        value = 2*single*contrast(j)[2]
        yield [k, x, 6*k*x, *(f"{v:.10f}" for v in j),
               f"{value:.10f}", f"{log(9/8):.10f}", f"{value-log(9/8):.10f}"]


if __name__ == "__main__":
    writer = csv.writer(sys.stdout, lineterminator="\n")
    products = constants()
    if sys.argv[1:] == ["--triangles"]:
        writer.writerow(["k", "x", "H", "triangle2", "triangle3", "triangle6",
                         "scaled_contrast", "limit", "error"])
        for k in (6, 30, 210):
            writer.writerows(triangles(k, products))
    else:
        writer.writerow(["P", "side", "pct", "p_above", "rows", "hits", "weight", "k",
                         "allowed", "diagonal", "j2", "j3", "j6", "off2", "off3", "off6",
                         "model2", "model3", "model6", "unit2", "unit3", "unit6",
                         "off62", "off63", "off_contrast", "model62", "model63",
                         "model_contrast", "unit_contrast", "residual6", "abs_residual6",
                         "abs_model_unit6", "I6_mass"])
        for P in (1009, 3163, 9973, 31607, 100003):
            for side in (0, 1):
                writer.writerows(experiment(P, side, products))
                sys.stdout.flush()
