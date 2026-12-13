"""Exact coordinate matchings of two ordered shapes, with anchor in position zero."""
from collections import Counter
from itertools import combinations, permutations, product


def matchings():
    for k in range(4):
        for a in combinations(range(3), k):
            for b in permutations(range(3), k):
                yield tuple(zip(a, b))


def classify(rows, cols):
    """Match the alternatives of the proof in SLOPE_SQUARES.md."""
    if (0, 0) in rows or (0, 0) in cols:
        return "common anchor line"
    pairs = rows+cols
    a = sum(y == 0 for x, y in pairs)
    b = sum(x == 0 for x, y in pairs)
    edges = [(x, y) for x, y in pairs if x and y]
    m = len(edges)
    if a+b >= 2 or (a+b == 1 and m >= 2):
        penalty = [34, 17, 0, 0, 0]
        exponent = -24*(a+b)+penalty[a+m]+penalty[b+m]
        if exponent > -14:
            raise ArithmeticError("prescription loss too large")
        return "prescriptions"
    if a+b == 1:
        if not edges:
            return "one pin"
        x, y = edges[0]
        if (x, 0) in pairs or (0, y) in pairs:
            return "corner on side"
        return "strip and edge"
    if m == 0:
        return "separated"
    if m == 1:
        return "one private match"
    degrees = sorted([sum(x == i for x, y in edges) for i in (1, 2)] +
                     [sum(y == i for x, y in edges) for i in (1, 2)])
    double = len(edges)-len(set(edges))
    return {(2, 0, (1, 1, 1, 1)): "two edges",
            (2, 0, (0, 1, 1, 2)): "two-edge path",
            (2, 1, (0, 0, 2, 2)): "double edge",
            (3, 0, (1, 1, 2, 2)): "three-edge path",
            (3, 1, (1, 1, 2, 2)): "double and single",
            (4, 0, (2, 2, 2, 2)): "four-cycle",
            (4, 2, (2, 2, 2, 2)): "two double edges"}[m, double, tuple(degrees)]


def counts():
    return Counter(classify(r, c) for r, c in product(matchings(), repeat=2))


if __name__ == "__main__":
    for key, n in sorted(counts().items()):
        print(f"{key:22} {n:4}")
