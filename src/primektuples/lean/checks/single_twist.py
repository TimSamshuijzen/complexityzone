"""One primitive twist of conductor 1080 at the two original gaps.

From the Lean directory run python -B checks/single_twist.py.
The finite cutoffs illustrate exact divisor identities only.
"""
import csv
from math import gcd, isqrt
import sys

from numba import njit
import numpy as np

from alignment import MIN_P
from determinant_lines import domains, inverse
from shared_prime import constants, correlations, ratios
from survival import primes_through


MOD = 1080


def character(s, r, j):
    eight = {(-1)**u*5**v % 8: (-1)**(s*u+v) for u in range(2) for v in range(2)}
    three = {pow(2, w, 27): np.exp(2j*np.pi*r*w/18) for w in range(18)}
    five = {pow(2, q, 5): 1j**(q*j) for q in range(4)}
    return np.array([eight.get(x % 8, 0)*three.get(x % 27, 0)*five.get(x % 5, 0)
                     for x in range(MOD)])


def transfer(h):
    """Six primitive partner characters and their complex coefficients."""
    eta = h//2
    omega = np.exp(2j*np.pi/3)
    qh = next(q for q in range(4) if (2**q-h) % 5 == 0)
    modes, weights = [], []
    for a in range(3):
        alpha = (1+2*omega)/3 if a == 0 else (1-omega)/3
        for j in (1, -1):
            beta = (-1+1j*j)/2
            weights.append(eta*alpha*beta*1j**(-j*qh))
            modes.append(character(1, (6*a-2) % 18, j % 4))
    return np.array(modes), np.array(weights)


def icbrt(n):
    k = int(round(n**(1/3)))
    while k**3 > n:
        k -= 1
    while (k+1)**3 <= n:
        k += 1
    return k


def mobius(limit):
    mu = np.ones(limit+1, dtype=np.int64)
    mu[0] = 0
    for p in primes_through(limit):
        mu[p::p] *= -1
        mu[p*p::p*p] = 0
    return mu


@njit
def sieve_row(p, last, h, U, Y, primes, prime, mu, chi, modes):
    """In the common class mod 6, sieve b, n and both divisor sums."""
    residue = 1 if p % 3 == h % 3 else 5
    start = p+(residue-p) % 6
    m = (last-start)//6 + 1
    partner = np.ones(m, dtype=np.int64)
    for r in primes[2:]:
        if r*r > p*last+h:
            break
        if r != p:
            first = (-(p*start+h) % r * inverse((6*p) % r, r)) % r
            for i in range(first, m, r):
                partner[i] = 0
    A = np.ones(m, dtype=np.int64)
    B = np.ones(m, dtype=np.int64)
    for d in range(7, max(U, Y)+1, 2):
        if mu[d] == 0 or d % 3 == 0 or d % 5 == 0:
            continue
        if d <= U:
            first = (-start*inverse(6 % d, d)) % d
            for i in range(first, m, d):
                A[i] += mu[d]
        if d <= Y:
            # Here d < p, by construction.
            first = (-(p*start+h) % d * inverse((6*p) % d, d)) % d
            for i in range(first, m, d):
                B[i] += mu[d]
    hits = plus = minus = 0
    sums = np.zeros(13, dtype=np.complex128)
    for i in range(m):
        n = start+6*i
        b = p*n+h
        if n % 5 == 0 or b % 5 == 0:
            continue
        x, y = int(prime[n]), partner[i]
        D, E = A[i]-x, B[i]-y
        phase = chi[n % 1080]
        if x and y:
            hits += 1
            sums[0] += phase
            for t in range(6):
                sums[7+t] += modes[t, b % 1080]
        sums[1] -= phase*x*E
        sums[2] += phase*D*E
        sums[3] += phase*x*B[i]
        sums[4] += phase*A[i]*y
        sums[5] += phase*A[i]*B[i]
        sums[6] += phase*x*(1-y)
        plus += x*max(E, 0)
        minus += x*max(-E, 0)
    return hits, plus, minus, sums


def local(p, h, corr, kernel, W):
    """Average of the real character product over legal starting residues."""
    r = np.arange(1, (len(kernel)-1)//6+1)
    w2 = np.where(r % 2, -1., 1.)
    w3 = np.where(r % 3, -.5, 1.)
    a = (36*p*r*(1 if h == 2 else -1)*3) % 5  # pd/h modulo 5
    w5 = np.where(a == 0, 1., np.where((a == 2) | (a == 3), -1., 0.))
    terms = 2*corr[5::6]*kernel[6::6]*w2*w3/W
    return np.array([terms.sum(), terms[r % 5 == 0].sum(), (terms*w5).sum()])


def experiment(P, side, products, pct=99):
    h = 2-4*side
    rows = domains(P, side, pct)[0]
    rows = rows[rows[:, 0] > MIN_P]
    limit = max(P, int(rows[:, 1].max()))
    primes = np.array(primes_through(limit), dtype=np.int64)
    prime = np.zeros(limit+1, dtype=np.bool_)
    prime[primes] = True
    mu = mobius(isqrt(P*P//MIN_P)+1)
    chi = character(0, 2, 2)
    modes, weights = transfer(h)
    single, four, avg = products
    totals = np.zeros((2, 25))
    for p, last in rows:
        U = min(icbrt(int(p)-1), P//p)
        Y = min(icbrt(int(p)**2-3), isqrt(P*P//p))
        hits, plus, minus, sums = sieve_row(p, last, h, U, Y, primes, prime, mu, chi, modes)
        T, one, both, pr, rp, rr, comp = sums[:7]
        mapped = weights@sums[7:]*chi[p % MOD].conjugate()
        if max(abs(mapped-T), abs(one+pr-T), abs(both+pr+rp-rr-T)) > 1e-8:
            raise ArithmeticError("row identity failed")
        n = np.arange(p, last+1, dtype=float)
        w = single*(p-1)/(p-2)/(np.log(n)*np.log(p*n+h))
        W = w.sum()
        kernel, _ = ratios(p, len(w), primes, four, avg)
        j6, j30, model = local(p, h, correlations(w), kernel, W)
        vals = [1, W, hits, plus, minus, T.real, T.imag, abs(T), abs(one), abs(T-one),
                abs(both), abs(T-both), abs(T+comp), abs(pr), abs(rp), abs(rr),
                abs(T)**2/W, hits/W, j6, j30, model, abs(T)**2/W-hits/W-model,
                abs(mapped-T), sum(abs(sums[7:])**2)/(6*W), abs(model-(4*j30-j6)/3)]
        totals[0] += vals
        if U >= 7:
            totals[1] += vals
    for label, s in zip(('all', 'U_ge_7'), totals):
        count, mass, hits, plus, minus = s[:5]
        if not count:
            continue
        values = [*s[5:16]/mass, *s[16:]/count]
        yield [P, ("CP", "PC")[side], pct, MIN_P, label, int(count), f"{mass:.8f}",
               int(hits), int(plus), int(minus), *(f"{v:.12f}" for v in values)]


if __name__ == "__main__":
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(["P", "side", "pct", "p_above", "sample", "rows", "weight", "hits",
                     "positive_weight", "negative_weight", "real", "imag", "abs_twist",
                     "abs_one", "one_error", "abs_both", "both_error", "complement_error",
                     "pr", "rp", "rr", "energy", "diagonal", "model6", "model30",
                     "model_twist", "residual", "transport_error", "six_mean_energy",
                     "model_split_L1"])
    products = constants()
    for P in (1009, 3163, 9973, 31607, 100003):
        for side in (0, 1):
            writer.writerows(experiment(P, side, products))
            sys.stdout.flush()
