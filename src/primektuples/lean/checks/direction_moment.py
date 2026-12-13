"""Second moment of the centered tests with the original scale average inside."""
import csv
from pathlib import Path
import sys

import numpy as np
from numba import njit

from cubic_lines import scales
from denominator_twists import allowed
from fixed_triangles import sample
from kloosterman_boxes import trace
from mobius_squares import archived, geometry, rectangle_bins
from partial_triples import add_masks, masks
from scalar_ratios import powers


@njit
def centered_test(labels, test, mean, det):
    values = np.zeros_like(mean)
    for i, a in enumerate(labels):
        for j, b in enumerate(labels):
            if det[i, j]:
                r = (b-a) % len(test)
                values[i, j] = test[r]/3-mean[i, j]
    return values


def active_forms(K, p):
    return np.array([(2*m, 5*r, m+7*r) for m, r in sample(K)[0]
                      if len({0, 2*m % p, 5*r % p, (m+7*r) % p}) == 4])


def moment(K, p, observer=None, *, first_only=False):
    orbit, f = powers(p), trace(p)
    n = p//2
    test, occ = masks(K, p, orbit)
    forms = active_forms(K, p)
    if first_only:
        forms = forms[:1]
    log = np.full(p, -1, dtype=int)
    log[orbit] = np.arange(p-1) % n
    cells, private, bits = geometry(K)
    coord = np.arange(K, 2*K)
    x, y = np.repeat(coord, K), np.tile(coord, K)
    X, Y = np.tile(x, len(forms)), np.tile(y, len(forms))
    det = X[:, None]*Y != Y[:, None]*X
    # Keep every vector separate. The block mean includes inadmissible grids.
    mean = np.zeros((2, 2, *det.shape), dtype=np.int32)

    def inputs(t):
        values = (t*y-t*t*x) % p
        return values, log[(forms[:, :1]*values % p).ravel()]

    for j, t in enumerate(map(int, orbit)):
        add_masks(mean[j % 2], inputs(t)[1], test, occ)
    mean = mean.sum(axis=1)/(3*n)
    blocks = np.zeros(det.shape)
    diagonal = same_direction = 0.
    for j, t in enumerate(map(int, orbit)):
        if not allowed(p, K, -t*t % p, t):
            continue
        scale, mass = scales(p, K, orbit, t)
        if not len(scale):
            continue
        values, labels = inputs(t)
        mask = centered_test(labels, test, mean[j % 2], det)
        amps = rectangle_bins(K, p, values, forms, scale, log, f, cells, private, bits, True)/K**4
        products = (amps.T @ (mass[:, None]*amps))*mask
        if observer is not None:
            observer(t, products, mask, scale, mass, amps)
        blocks += products
        same_direction += np.sum(products**2)
        squares = mass[:, None]*amps**2
        diagonal += np.sum((squares.T @ squares)*mask**2)
    total = np.sum(blocks**2)
    scaled = blocks.sum()*256/K**8
    old = np.loadtxt(Path(__file__).with_name("partial_triples_by_det.csv"),
                     delimiter=",", skiprows=1)
    rows = old[(old[:, 0] == K) & (old[:, 3] != 0)]
    if not first_only:
        np.testing.assert_allclose(scaled, rows[:, 6].sum()-rows[:, 9:].sum(), atol=1e-16)
    return (K, p, scaled, total/K**4, diagonal/K**4,
            (same_direction-diagonal)/K**4, (total-same_direction)/K**4)


HEADER = "K,p,covariance_x256,second_moment,diagonal,same_direction_other_scale,other_direction"


def output(writer, cutoff=6):
    writer.writerow(HEADER.split(","))
    for K, C in archived():
        if K <= cutoff and len(C) % 6 == 1:
            row = moment(K, len(C))
            writer.writerow([*row[:2], *(f"{x:.14g}" for x in row[2:])])


if __name__ == "__main__":
    output(csv.writer(sys.stdout, lineterminator="\n"), int(sys.argv[1]) if len(sys.argv) > 1 else 6)
