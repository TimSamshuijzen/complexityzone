"""First-scalar groups before squaring and their two-sample second moments."""
import csv
from pathlib import Path
import sys

import numpy as np

from direction_moment import active_forms
from large_height import sample_data
from partial_triples import masks
from scalar_ratios import powers


def fibre_moments(amps, mass, members):
    """Sum E u^2 over the occupied fibres, with the vector diagonal separated."""
    diagonal = other = 0.
    for block in members:
        a = amps[:, block[block >= 0]]
        gram = a.T @ (mass[:, None]*a)
        diagonal += (gram.diagonal()**2).sum()
        other += (np.triu(gram, 1)**2).sum()*2
    return diagonal, other


def single_split(K, p, data, forms):
    amps, loc, mass, _, labels, members = data
    g = powers(p)
    log = np.full(p, -1, dtype=int)
    log[g] = np.arange(p-1)
    f = masks(K, p, g)[0]/3
    x, y = np.divmod(members[:, 0] % (K*K), K)
    x, y = x+K, y+K
    nonparallel = (x[:, None]*y != y[:, None]*x)
    shifts = log[forms[members[:, 0]//(K*K), 0] % p]
    projs = np.column_stack([amps[:, m[m >= 0]].sum(axis=1) for m in members])
    norm = 256/K**8
    split = np.zeros(3)
    threshold = K**(1/18)
    individual = np.where(abs(amps) <= threshold/K**2, amps, 0.)
    small = np.column_stack([individual[:, m[m >= 0]].sum(axis=1) for m in members])
    # Each stored direction has a contiguous run of scale rows.
    starts = np.searchsorted(loc, np.arange(len(labels)+1))
    for j, lab in enumerate(labels):
        field = lab+shifts
        test = f[(field[None, :]-field[:, None]) % len(f)]*nonparallel
        rows = slice(starts[j], starts[j+1])
        a = projs[rows]
        for k, b in enumerate((a, np.where(abs(a) <= threshold, a, 0.), small[rows])):
            split[k] += np.sum((b.T @ (mass[rows, None]*b))*test)
    return split*norm


HEADER = ("K,p,vectors,vector_diagonal,distinct_vectors,nonparallel_x256,"
          "small_groups_x256,small_anchors_x256")


def output(writer, cutoff=8):
    writer.writerow(HEADER.split(","))
    for K, p in ((5, 631), (6, 1297), (8, 4099)):
        if K > cutoff:
            continue
        forms = active_forms(K, p)
        if K == 8:
            forms = forms[:1]
        data, _ = sample_data(K, p, K == 8)
        d, o = fibre_moments(data[0], data[2], data[5])
        totals = single_split(K, p, data, forms)
        if K != 8:
            old = np.loadtxt(Path(__file__).with_name("partial_triples_by_det.csv"),
                             delimiter=",", skiprows=1)
            target = old[(old[:, 0] == K) & (old[:, 3] != 0), 6].sum()
            np.testing.assert_allclose(totals[0], target, atol=1e-16)
        writer.writerow([K, p, len(forms), *(f"{v:.14g}" for v in (d, o, *totals))])


if __name__ == "__main__":
    output(csv.writer(sys.stdout, lineterminator="\n"), int(sys.argv[1]) if len(sys.argv) > 1 else 8)
