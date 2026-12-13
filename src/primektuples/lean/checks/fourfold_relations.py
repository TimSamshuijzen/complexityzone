"""Arithmetic relations in ordered fourfold products of the K=6 archive."""
import csv
from itertools import combinations_with_replacement, islice, permutations, product
from math import isqrt
import sys

import numpy as np

from numerator_sums import conflicts, fractions, read
from scalar_ratios import powers


def compress(rows, p):
    """Fold inverse pairs only. All the tests are invariant under these flips."""
    representatives = [r for r in rows if r[0] < r[1]]
    reverse = {(r[1], r[0]): r for r in rows}
    if 2*len(representatives) != len(rows):
        raise ValueError("the list must be closed under inversion and have no diagonal")
    support = {}
    for u, v, _, j, _ in rows:
        support.setdefault(j, set()).update((u, v))
    weights = []
    for u, v, _, j, s in representatives:
        t = reverse[u, v]
        if support[j] != support[t[3]] or abs(s-t[4]) > 1e-12:
            raise ValueError("inversion must preserve supports and scores")
        weights.append(s+t[4])
    ids = {r[:2]: i for i, r in enumerate(rows)}
    idx = [ids[r[:2]] for r in representatives]
    graph = conflicts(rows, "endpoints")[np.ix_(idx, idx)]
    log = np.full(p, -1, dtype=int)
    log[powers(p)] = np.arange(p-1) % ((p-1)//6)
    logs = np.array([log[u*pow(v, -1, p) % p] for u, v, *_ in representatives])
    return (np.array(weights), graph, logs, [r[:2] for r in representatives],
            np.array([r[2] == 1 for r in representatives]))


def valuations(reps):
    """Prime exponent vectors for the small numerators and denominators."""
    J = max(max(t) for t in reps)
    if J > 18:
        raise ValueError("this exact determinant check is for the archived range up to 18")
    primes = [q for q in range(2, J+1) if all(q % j for j in range(2, isqrt(q)+1))]
    a = np.zeros((J+1, len(primes)), dtype=np.int64)
    for k, q in enumerate(primes):
        h = q
        while h <= J:
            a[h::h, k] += 1
            h *= q
    return np.array([a[u]-a[v] for u, v in reps])


def dependent(gram, idx):
    """Zero Gram determinant over the integers, with no numerical rank tolerance."""
    # Up to 18 each row has l1 norm <= 8. Even 24*64**4 fits int64.
    det = np.zeros(len(idx[0]), dtype=np.int64)
    for perm in permutations(range(4)):
        parity = sum(perm[i] > perm[j] for i in range(4) for j in range(i+1, 4))
        term = (-1)**parity
        for i, j in enumerate(perm):
            term = term*gram[idx[i], idx[j]]
        det += term
    if np.any(det < 0):
        raise ArithmeticError("Gram determinant must be nonnegative")
    return det == 0


def short_relation(logs, idx, order):
    """Exponents in {-1,0,1}, at least two used, modulo sign and cubic roots."""
    x = logs[np.array(idx)]
    hit = np.zeros(len(idx[0]), dtype=bool)
    # Choose the first nonzero coefficient positive, up to simultaneous sign.
    for i in range(3):
        for rest in product((-1, 0, 1), repeat=3-i):
            if any(rest):
                t = x[i].copy()
                for j, sign in enumerate(rest, i+1):
                    if sign:
                        t += sign*x[j]
                hit |= t % order == 0
    return hit


def contributions(w, C, logs, reps, one, order, batch=32768):
    """Split the two relation tests further by number of one-member positions."""
    v = valuations(reps)
    gram = v @ v.T
    result = np.zeros((5, 2, 2, 7))
    choices = combinations_with_replacement(range(len(w)), 4)
    while True:
        t = list(islice(choices, batch))
        if not t:
            break
        idx = np.array(t, dtype=int).T
        a, b, c, d = idx
        # A triple repetition cannot contribute to even one compatible matching.
        keep = (a != c) & (b != d)
        idx = idx[:, keep]
        a, b, c, d = idx
        n = (((~C[a, b]) & (~C[c, d])).astype(int)
             + ((~C[a, c]) & (~C[b, d])) + ((~C[a, d]) & (~C[b, c])))
        keep = n > 0
        if not keep.any():
            continue
        idx, n = idx[:, keep], n[keep]
        permutations_per_tuple = 24 >> (idx[1:] == idx[:-1]).sum(axis=0)
        mass = permutations_per_tuple*w[idx].prod(axis=0)
        full = n == 3
        # D4 uses all six compatible pairs. 3 D2^2 sums three matchings.
        rr = dependent(gram, idx).astype(int)
        mm = short_relation(logs, idx, order).astype(int)
        codes = 4*one[idx].sum(axis=0)+2*rr+mm
        for k, values in enumerate((16*permutations_per_tuple*full, 16*permutations_per_tuple*n,
                                    mass*full, mass*n, mass*(n-full),
                                    abs(mass)*full, abs(mass)*(n-full))):
            result[..., k] += np.bincount(codes, weights=values, minlength=20).reshape(5, 2, 2)
    return result


def output(writer):
    K, p = 6, 1297
    band, data = read()
    rows = fractions(K, p, band, 1.e9*data["distinct"])
    writer.writerow(("K,p,one_member_positions,rational_dependency,short_modular_relation,"
                     "D4_count,three_D2sq_count,D4,three_D2sq,defect,abs_D4,abs_defect").split(","))
    totals = contributions(*compress(rows, p), (p-1)//6)
    for j in (*range(5), "all"):
        table = totals.sum(axis=0) if j == "all" else totals[j]
        for r, m in product(range(2), repeat=2):
            nd, npair, *values = table[r, m]
            writer.writerow([K, p, j, r, m, int(nd), int(npair), *(f"{v:.12g}" for v in values)])


if __name__ == "__main__":
    output(csv.writer(sys.stdout, lineterminator="\n"))
