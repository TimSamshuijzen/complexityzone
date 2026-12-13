"""Hold one two-member orbit fixed and vary the three one-member orbits."""
import csv
import sys

import numpy as np

from fourfold_relations import compress, fractions, read, short_relation


def roots():
    p = 1297
    band, data = read()
    mass = 1.e9*data["distinct"]
    diff = mass.mean(axis=0)-mass
    rows = fractions(6, p, band, mass)
    count = band.sum(axis=0)
    w, C, logs, _, _ = compress([r for r in rows if r[2] == 1], p)
    group = [r[3] for r in rows if r[2] == 1 and r[0] < r[1]]
    support = {}
    for u, v, _, j, _ in rows:
        support.setdefault(j, set()).update((u, v))
    a, b, c = np.indices((len(w),)*3).reshape(3, -1)
    ab, ac, bc = (~C[a, b]).astype(int), (~C[a, c]).astype(int), (~C[b, c]).astype(int)
    wt = w[a]*w[b]*w[c]
    for j in np.flatnonzero(count == 2):
        missing = np.flatnonzero(band[:, j] == 0)[0]
        hole = diff[missing, j]
        separate = np.array([support[i].isdisjoint(support[j]) for i in group])
        da, db, dc = separate[a], separate[b], separate[c]
        paired = ab*dc+ac*db+bc*da
        full = ab*ac*bc*da*db*dc
        summands = (paired-full)*wt
        bad = short_relation(np.append(logs, j), (a, b, c, np.full_like(a, len(w))), (p-1)//6)
        total = summands[~bad].sum()
        yield j, hole, summands.sum(), total, -4*hole*total


def output(writer):
    writer.writerow("K,p,orbit,missing_score,triple,filtered_triple,filtered_mixed".split(","))
    for j, *values in roots():
        writer.writerow([6, 1297, j, *(f"{v:.12g}" for v in values)])


if __name__ == "__main__":
    output(csv.writer(sys.stdout, lineterminator="\n"))
