"""Three directions at one common-cell pair, keeping the original denominator law."""
import csv
from pathlib import Path
import sys

import numpy as np
from numba import njit

from mobius_squares import archived
from partial_triples import masks, rows
from scalar_ratios import powers


def quadratic(p, g):
    chi = np.zeros(p, dtype=int)
    chi[g[::2]] = 1
    chi[g[1::2]] = -1
    return chi


@njit
def partners(p, K, t, root, chi):
    """For each nonparallel pair mark which of T(t), T^2(t) stay in its square class."""
    result = np.full((K*K, K*K), -1, dtype=np.int64)
    for i in range(K*K):
        x, y = K+i//K, K+i % K
        a = (y-t*x) % p
        for j in range(K*K):
            u, v = K+j//K, K+j % K
            if x*v == y*u:
                continue
            b = (v-t*u) % p
            bits = 1
            for r in range(1, 3):
                b = root*b % p
                top = (v*a-y*b) % p
                bottom = (u*a-x*b) % p
                if chi[top]*chi[bottom] == chi[t]:
                    bits += 1 << r
            result[i, j] = bits
    return result


@njit
def add_cycle(sums, edges, K, labels, gram, band, occ, bits):
    """One allowed t. Relabel it as each of the three positions in the cycle."""
    n = len(band)
    k = n//3
    for i in range(len(labels)):
        for j in range(len(labels)):
            b = bits[i % (K*K), j % (K*K)]
            if b < 0:
                continue
            g = (labels[j]-labels[i]) % n
            r = occ[g]
            if not r:
                continue
            w = gram[i, j]
            # In sign-quotient logs the cube root has exponent 2*k = -k.
            for pos in range(3):
                if band[(g+k*pos) % n]:
                    code = ((b << pos) | (b >> (3-pos))) & 7
                    sums[r, code, pos] += w
            for step in (1, 2):
                change = band[(g-k*step) % n]-band[g]
                edges[r, b, (b >> step) & 1] += w*change/3


def cycle_table(K, C):
    p = len(C)
    g = powers(p)
    chi = quadratic(p, g)
    zeta = int(g[(p-1)//3])
    test, occ = masks(K, p, g)
    band = (occ-test)//3
    sums, edges = np.zeros((4, 8, 3)), np.zeros((4, 8, 2))

    def observe(t, labels, gram):
        bits = partners(p, K, t, zeta, chi)
        add_cycle(sums, edges, K, labels, gram, band, occ, bits)

    actual = np.array(list(rows(K, C, observe)))
    old = np.loadtxt(Path(__file__).with_name("partial_triples_by_det.csv"),
                     delimiter=",", skiprows=1)
    np.testing.assert_allclose(actual, old[old[:, 0] == K], atol=1e-16, rtol=1e-9)
    target = actual[actual[:, 3] != 0, 4:6].sum(axis=0)
    for r in (1, 2, 3):
        total = 0.
        for size in (1, 2, 3):
            use = [b for b in range(8) if b.bit_count() == size]
            direction = sums[r, use].sum(axis=0)
            across, within = edges[r, use].sum(axis=0)
            delta = direction @ np.array([-2., 1., 1.])/3
            np.testing.assert_allclose(delta, across+within, atol=1e-15)
            np.testing.assert_allclose(direction[1], direction[2], atol=1e-15)
            total += delta
            yield K, p, r, size, *direction, within, across, delta
        np.testing.assert_allclose(total, target[r-1] if r < 3 else 0., atol=1e-15)


HEADER = "K,p,occupancy,in_class,W0,W1,W2,within_class,cross_boundary,delta"


def output(writer, cutoff=8):
    writer.writerow(HEADER.split(","))
    for K, C in archived():
        if K <= cutoff and len(C) % 6 == 1:
            for row in cycle_table(K, C):
                writer.writerow([*row[:4], *(f"{x:.14g}" for x in row[4:])])


if __name__ == "__main__":
    output(csv.writer(sys.stdout, lineterminator="\n"), int(sys.argv[1]) if len(sys.argv) > 1 else 8)
