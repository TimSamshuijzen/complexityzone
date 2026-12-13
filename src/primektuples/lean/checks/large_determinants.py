"""Large determinant bands at h=2. Run from the Lean directory."""
import csv
from math import ceil
import sys

import numpy as np

from fixed_triangles import sample
from gap_averages import directions
from kloosterman_boxes import trace
from rectangle_overlaps import pairs
from scalar_ratios import features
from selected_rectangles import next_prime
from shared_cells import one_cell_matrix, one_cell_sum


def mean_rectangles(p, K, u, v, f):
    """E_r H_R(2r), via a K by K Gram matrix for each row pair."""
    x = np.arange(K, 2*K)
    labels = (u*x[:, None] + v*x) % p
    values = f[(2*np.arange(p)[:, None, None]*labels) % p].transpose(1, 2, 0).copy()
    i, j = pairs(K).T
    # Block the row pairs to limit temporary storage.
    result = []
    for start in range(0, len(i), 6):
        sl = slice(start, start+6)
        a = values[i[sl]] * values[j[sl]]
        gram = a @ a.transpose(0, 2, 1)
        result.append(gram[:, i, j]/p)
    return np.concatenate(result).ravel()


def centered(p, K, u, v, f, B, T=(2, 0, 5), S=(2, 1, 7)):
    """One denominator pair. Output 16 times the vector Z in the note."""
    m, n = np.asarray(B).T
    s = T[0]*m % p
    if T[0] != S[0] or np.any(s == 0):
        raise ValueError("use equal first rows and nonzero first scalars")
    t, r = ((b*m+c*n) % p for _, b, c in (T, S))
    indices = np.unique(np.r_[0, s, t, r])
    H = features(p, K, u, v, f, 2*indices % p)
    first, left, right = H[np.searchsorted(indices, [s, t, r])]
    x = first*left*((s != t) & (t != 0))[:, None]
    coeff = one_cell_sum(x, one_cell_matrix(K))*first
    mean = mean_rectangles(p, K, u, v, f) - (H[0]+first)/p
    actual = right*((s != r) & (r != 0))[:, None]
    return (16/K**8)*np.sum(coeff*(actual-mean), axis=1)


def determinants(B):
    m, n = np.asarray(B).T
    return np.outer(m, n)-np.outer(n, m)


def signed_stats(Z, det, mask, q, keep):
    """Signed sum, absolute mass, spectral split and modular discrepancy."""
    G = Z.T @ Z/len(Z)
    signed = np.sum(G[mask])
    mass = np.sum(((abs(Z).T @ abs(Z))/len(Z))[mask])
    eig, V = np.linalg.eigh(G)
    values = eig * np.sum(V*(mask @ V), axis=0)
    np.testing.assert_allclose(values.sum(), signed, atol=1e-14)
    buckets = np.bincount(det[mask] % q, weights=G[mask], minlength=q)
    discrepancy = np.max(abs(buckets[1:] - signed*q/(q*q-1)))
    alignment = V.sum(axis=0)**2
    total = np.mean(Z.sum(axis=1)**2)
    np.testing.assert_allclose(eig @ alignment, total, atol=1e-14)
    return (signed, mass, np.trace(G), eig[-1], values[-1],
            values[:-keep].sum(), buckets[0], discrepancy,
            total, alignment[-1]/len(G), eig[-1]*alignment[-1])


def profile(K):
    if K < 4:
        raise ValueError("need a nonempty large band")
    B = sample(K)[0]
    p, L = next_prime(K**4), K*K//8
    q = next_prime(L)
    f = trace(p)
    Z = np.stack([centered(p, K, u, v, f, B) for u, v, _ in directions(p, K)])
    det = determinants(B)
    mask = (2*abs(det) >= L*L) & (det % p != 0)
    keep = ceil(len(B)**(5/6))
    stats = signed_stats(Z, det, mask, q, keep)
    return [K, p, L, len(B), len(Z), int(mask.sum()), q, keep,
            *(f"{v:.12g}" for v in stats)]


if __name__ == "__main__":
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(["K", "p", "L", "pairs", "denominators", "ordered", "q", "keep",
                     "signed", "absolute", "trace", "largest_eigenvalue",
                     "first_contribution", "tail", "zero_residue", "max_nonzero_error",
                     "constant_total", "leading_overlap_sq", "leading_constant_term"])
    for K in range(4, 11):
        writer.writerow(profile(K))
