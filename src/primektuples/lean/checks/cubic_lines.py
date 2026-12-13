"""Two cubic lines and exact input collisions for the gap-two one-cell sum."""
import csv
from itertools import permutations, product
import sys

import numpy as np

from denominator_twists import allowed, support, torus, transform
from even_ratios import triangular_bounds
from fixed_triangles import sample
from gap_averages import denominators
from kloosterman_boxes import trace
from scalar_ratios import powers
from selected_rectangles import next_prime


def line_values(H, T, s):
    """Average at a prescribed offset along the line of slope s."""
    n = len(H)
    j = np.arange(n)
    values = np.mean(T[(j[:, None]-s*j) % n, j], axis=1)
    np.testing.assert_allclose(np.fft.fft(values)/n, H[j, s*j % n], atol=1e-14)
    return np.maximum(values, 0.)


def direct_line(F, logs):
    """Both signs, with the first denominator ranging over its square class."""
    q = len(F)
    n = q//2
    j = np.arange(n)
    i = logs[:, 0, None]-4*j
    k = logs[:, 1, None]-2*j
    return (F[i % q, k % q]+F[(i+n) % q, (k+n) % q]).mean()/2


def profile(K):
    if K < 4:
        raise ValueError("the archived sample starts at K=4")
    p, B = next_prime(K**4), sample(K)[0]
    orbit = powers(p)
    logs = support(p, K, orbit)
    F = torus(p, K, orbit, B)
    H, T, _ = transform(F, logs)
    n = len(T)
    L = (n+K-1)//K
    values = line_values(H, T, 3)
    np.testing.assert_allclose(values, line_values(H, T, -3), atol=1e-14)
    np.testing.assert_allclose(values[0], direct_line(F, logs), atol=1e-14)
    bounds = triangular_bounds(values[:, None], L)[:, 0]
    spectrum = np.fft.fft(values)/n
    data = (T[0, 0], values[0], values.mean(), values[0]-values.mean(),
            abs(spectrum[1:]).sum(), bounds.min(), bounds.mean(), bounds.max())
    return [K, p, len(B), len(logs), n, L, *(f"{v:.12g}" for v in data)]


def slots(p, K, B):
    """Each row has 15 labels. The first is used twice in the trace product."""
    triples = list(permutations(range(K, 2*K), 3))
    rows = []
    for m, n in B:
        s, t, r = (2*m) % p, (5*n) % p, (m+7*n) % p
        if not s*t*r or s in (t, r):
            continue
        for (x, X, A), (y, Y, C) in product(triples, repeat=2):
            R = [(x, y), (x, Y), (X, y), (X, Y)]
            Q = [(x, y), (x, C), (A, y), (A, C)]
            rows.append([(a*i % p, a*j % p) for a, cells in
                         ((s, R+Q[1:]), (t, R), (r, Q)) for i, j in cells])
    return np.array(rows, dtype=int).reshape(-1, 15, 2)


def disjoint_mask(p, labels, ratios=(1,)):
    """Ordered pairs with no forbidden right/left ratio, taking the exact union."""
    size = len(labels)
    present = np.zeros((p, size), dtype=np.uint8)
    present[labels, np.arange(size)[:, None]] = 1
    packed = np.packbits(present, axis=1)
    collision = np.zeros((size, packed.shape[1]), dtype=np.uint8)
    for r in ratios:
        collision |= np.bitwise_or.reduce(packed[(r*labels) % p], axis=1)
    return np.unpackbits(~collision, axis=1, count=size)


def scales(p, K, orbit, t):
    """Count all (d,e,sign) for which t=e/(a^2*d) is in the orbit."""
    pairs = list(denominators(p, K))
    values = []
    for d, e in pairs:
        if pow(e*pow(t*d, -1, p) % p, (p-1)//2, p) != 1:
            continue
        c = 2*pow(1080*e**3, -1, p)
        values.extend((c % p, -c % p))
    unique, mult = np.unique(np.array(values, dtype=int), return_counts=True)
    return unique, mult/(len(pairs)*len(orbit))


def collision_profile():
    """Exhaust the two shape sums together at K=4. Units include the factor 256."""
    K = 4
    p, B = next_prime(K**4), sample(K)[0]
    orbit, f = powers(p), trace(p)
    X = slots(p, K, B)
    stats = np.zeros(8)
    half = pow(2, -1, p)
    small = (1, -1, 2, -2, half, -half)
    for t in map(int, orbit):
        u, v = -t*t % p, t
        if not allowed(p, K, u, v):
            continue
        a, mass = scales(p, K, orbit, t)
        if not len(a):
            continue
        labels = (u*X[:, :, 0]+v*X[:, :, 1]) % p
        active = np.all(np.diff(np.sort(labels, axis=1), axis=1) != 0, axis=1)
        vals = f[(a[:, None, None]*labels) % p]
        terms = (16/K**8)*vals[:, :, 0]*vals.prod(axis=2)
        clean = terms[:, active]
        mask = disjoint_mask(p, labels[active])
        raw, inside = terms.sum(axis=1), clean.sum(axis=1)
        free = np.einsum("ij,ij->i", clean @ mask, clean)
        wide = disjoint_mask(p, labels[active], small)
        far = np.einsum("ij,ij->i", clean @ wide, clean)
        bins = np.array([np.bincount(labels[active, 0], weights=row, minlength=p)
                         for row in clean])
        hit = np.sum(bins**2, axis=1)
        stats += np.array([np.ones(len(a)), raw**2, (raw-inside)**2, inside**2,
                           hit, inside**2-free, free, far]) @ mass
    return stats


if __name__ == "__main__":
    writer = csv.writer(sys.stdout, lineterminator="\n")
    if sys.argv[1:] == ["--collisions"]:
        writer.writerow(["K", "admissible_fraction", "raw", "internal_norm_sq",
                         "clean", "first_slot_hit", "any_cross_hit", "no_cross_hit",
                         "no_height_two_ratio"])
        writer.writerow([4, *(f"{x:.12g}" for x in collision_profile())])
    elif not sys.argv[1:]:
        writer.writerow(["K", "p", "directions", "denominators", "even", "length",
                         "fixed", "cubic", "joint_mean", "signed_nontrivial",
                         "absolute_nontrivial", "min_triangle", "mean_triangle", "max_triangle"])
        for K in range(4, 7):
            writer.writerow(profile(K))
    else:
        raise SystemExit("use no argument or --collisions")
