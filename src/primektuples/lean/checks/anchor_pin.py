"""One anchor row prescribed as a private row on the opposite side."""
import csv
import sys

from private_row import calculate


CLASSES = ("neither", "anchor", "pinned", "both")


def output(writer, cutoff=6, workers=4):
    writer.writerow("K,p,vectors,edges,patterns,large_side,X,signed_x256,abs_sample_x256".split(","))
    for K, p in ((6, 1297), (7, 2437)):
        if K > cutoff:
            continue
        count, edges, patterns, result = calculate(K, p, workers, anchor_pin=True)
        for i, status in enumerate(CLASSES):
            for j, row in enumerate(result[i]):
                writer.writerow([K, p, count, edges, patterns, status, K+j,
                                 *(f"{v:.14g}" for v in row)])


if __name__ == "__main__":
    output(csv.writer(sys.stdout, lineterminator="\n"), int(sys.argv[1]) if len(sys.argv)>1 else 6)
