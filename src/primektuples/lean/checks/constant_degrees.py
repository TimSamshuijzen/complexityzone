"""Exact degree certificates for the selected pair, for K=4,5,6."""
import csv
from math import gcd, isqrt
import sys

import numpy as np

from fixed_triangles import sample
from gap_averages import directions
from rectangle_overlaps import pairs
from selected_rectangles import next_prime
from shared_cells import one_cell_matrix


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n)+1))


def place(p):
    """Choose a split rational prime and the image of the p-th root."""
    for k in range(10**6//p, 2*10**6//p):
        ell = k*p+1
        if prime(ell):
            for a in range(2, ell):
                root = pow(a, k, ell)
                if root != 1:
                    return ell, root
    raise ArithmeticError("no split prime in the search interval")


def raw_trace(p, ell, root):
    phase = np.array([pow(root, i, ell) for i in range(p)], dtype=np.int64)
    x = np.arange(1, p, dtype=np.int64)
    ix = np.array([pow(int(i), -1, p) for i in x], dtype=np.int64)
    return phase[(x+np.arange(p)[:, None]*ix) % p].sum(axis=1) % ell


def field_radial(p, K, u, v, f, B, powers, ell):
    """Reduce 16*z exactly. Each H uses four raw sums divided by p^2."""
    x = np.arange(K, 2*K)
    labels = (u*x[:, None]+v*x) % p
    values = f[(2*np.arange(p)[:, None, None]*labels) % p]
    a, b = pairs(K).T
    rows = (values[:, a, :]*values[:, b, :]) % ell
    H = ((rows[..., a]*rows[..., b]) % ell)*pow(p, -2, ell) % ell
    W = one_cell_matrix(K).astype(np.int64)
    base = (H.sum(axis=0)-H[0]) % ell
    z = np.zeros((len(powers), len(B)), dtype=np.int64)
    for j, (m, n) in enumerate(B):
        s, t, r = 2*m % p, 5*n % p, (m+7*n) % p
        if not s or not t or s == t:
            continue
        first = H[s*powers % p]
        left = first*H[t*powers % p] % ell
        coeff = ((W @ left @ W.T) % ell)*first % ell
        right = H[r*powers % p] if r and r != s else 0
        delta = (right - (base-first)*pow(p, -1, ell)) % ell
        z[:, j] = np.sum(coeff*delta, axis=(1, 2)) % ell
    return (16*pow(K, -8, ell) % ell)*z % ell


def solve(M, b, ell):
    n = len(b)
    A = np.column_stack((M, b)) % ell
    for j in range(n):
        pos = np.flatnonzero(A[j:, j])
        if not len(pos):
            raise ArithmeticError("singular trace matrix at the chosen prime")
        k = j + pos[0]
        A[[j, k]] = A[[k, j]]
        A[j] = A[j]*pow(int(A[j, j]), -1, ell) % ell
        factors = A[:, j].copy()
        factors[j] = 0
        A = (A-factors[:, None]*A[j]) % ell
    return A[:, -1]


def charpoly(traces, ell):
    """Newton identities. Coefficients returned in descending order."""
    c = [1]
    for i in range(1, len(traces)+1):
        acc = sum(int(traces[j-1])*c[i-j] for j in range(1, i+1))
        c.append(-acc*pow(i, -1, ell) % ell)
    return tuple(c)


def characteristic(M, ell):
    X, traces = np.eye(len(M), dtype=np.int64), []
    for _ in range(len(M)):
        X = X @ M % ell
        traces.append(np.trace(X) % ell)
    return charpoly(traces, ell)


def three_polynomials(G, ell):
    """Spectra of G, the squared overlaps, and the weighted contributions."""
    n = len(G)
    mats = [np.eye(n, dtype=np.int64)]
    for _ in range(2*n-2):
        mats.append(mats[-1] @ G % ell)
    tr = np.array([np.trace(M) % ell for M in mats])
    m = np.array([M.sum() % ell for M in mats[:n]])
    i = np.arange(n)
    c = solve(tr[i[:, None]+i], m, ell)
    W = sum(x*M for x, M in zip(c, mats)) % ell
    return (charpoly(tr[1:n+1], ell), characteristic(W*pow(n, -1, ell) % ell, ell),
            characteristic(G @ W % ell, ell))


def poly_product(a, b, P, ell):
    """Multiply ascending coefficient vectors modulo monic descending P."""
    n = len(P)-1
    c = np.convolve(a, b) % ell
    mod = np.asarray(P[::-1], dtype=np.int64)
    for i in range(len(c)-1, n-1, -1):
        c[i-n:i+1] = (c[i-n:i+1]-c[i]*mod) % ell
    return c[:n]


def irreducible(P, ell):
    """Frobenius test for a monic polynomial of prime degree."""
    n = len(P)-1
    if not prime(n) or P[0] != 1:
        raise ValueError("use monic polynomials of prime degree")
    X = np.eye(n, dtype=np.int64)[1]

    def frobenius(y):
        z, e = np.eye(n, dtype=np.int64)[0], ell
        while e:
            if e % 2:
                z = poly_product(z, y, P, ell)
            y = poly_product(y, y, P, ell)
            e //= 2
        return z

    y = frobenius(X)
    # No linear factor iff multiplication by X^ell-X is invertible.
    cols = [(y-X) % ell]
    for _ in range(1, n):
        cols.append(poly_product(cols[-1], X, P, ell))
    try:
        solve(np.stack(cols, axis=1), X, ell)
    except ArithmeticError:
        return False
    for _ in range(n-1):
        y = frobenius(y)
    return np.array_equal(y, X)


def certify(K):
    if K not in (4, 5, 6):
        raise ValueError("the certificate uses these three prime box sizes only")
    p, B = next_prime(K**4), sample(K)[0]
    ell, root = place(p)
    f = raw_trace(p, ell, root)
    squares = np.arange(1, (p+1)//2, dtype=np.int64)**2 % p
    G = np.zeros((len(squares), len(B), len(B)), dtype=np.int64)
    count = 0
    for u, v, _ in directions(p, K):
        Z = field_radial(p, K, u, v, f, B, squares, ell)
        G = (G+Z[:, :, None]*Z[:, None, :]) % ell
        count += 1
    G = G*pow(count, -1, ell) % ell
    polys = [three_polynomials(M, ell) for M in G]
    distinct = [len(set(col)) for col in zip(*polys)]
    # Transposing the grid swaps d,e and negates the scalar.
    orbit_size = (p-1)//gcd(p-1, 4)
    if p % 4 == 1:
        indices = {int(r): i for i, r in enumerate(squares)}
        if not np.array_equal(G, G[[indices[p-int(r)] for r in squares]]):
            raise ArithmeticError("transpose identity failed")
    if distinct != [orbit_size]*3:
        raise ArithmeticError("coefficient fields not certified")
    for rho, triple in zip(squares, polys):
        if all(irreducible(P, ell) for P in triple):
            return [K, p, len(B), ell, root, int(rho), *distinct, len(B)*orbit_size]
    raise ArithmeticError("no common irreducible reduction")


if __name__ == "__main__":
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(["K", "p", "pairs", "ell", "root", "square", "distinct_eigen",
                     "distinct_overlap", "distinct_weight", "degree"])
    for K in (4, 5, 6):
        writer.writerow(certify(K))
