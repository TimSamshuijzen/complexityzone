"""Read the folded ratio list and pair the three entries of each orbit with the band."""
import csv
from pathlib import Path
import sys

import numpy as np


def read():
    with Path(__file__).with_name("cubic_rotations.csv").open(newline="") as src:
        rows = list(csv.DictReader(src))
    n = len(rows)
    if n % 3 or any(int(r["index"]) != i or int(r["orbit"]) != i % (n//3)
                    for i, r in enumerate(rows)):
        raise ValueError("the ratio list is not in cubic rotation order")
    band = np.array([int(r["band"]) for r in rows]).reshape(3, -1)
    masses = {name: np.array([float(r[name+"_x256"]) for r in rows]).reshape(3, -1)
              for name in ("axes", "distinct")}
    return band, masses


def contrasts(band, mass):
    """Signed score and sum of squared deviations per orbit, before any sorting."""
    centered = mass-mass.mean(axis=0)
    return -(centered*band).sum(axis=0), (centered**2).sum(axis=0)


def output(writer):
    band, data = read()
    count = band.sum(axis=0)
    writer.writerow("sample,occupancy,triples,signed_x256,absolute_x256,max_abs_x256,centered_sq_x256_sq".split(","))
    for name, masses in data.items():
        score, variance = contrasts(band, masses)
        for k in range(4):
            keep = count == k
            # Empty and full triples cancel by the exact identity.
            s = score[keep] if k in (1, 2) else np.zeros(keep.sum())
            writer.writerow([name, k, keep.sum(), *(f"{v:.14g}" for v in
                             (s.sum(), abs(s).sum(), abs(s).max(initial=0.), variance[keep].sum()))])


if __name__ == "__main__":
    output(csv.writer(sys.stdout, lineterminator="\n"))
