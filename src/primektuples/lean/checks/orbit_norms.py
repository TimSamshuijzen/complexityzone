"""Distinguished band members, missing members and the primitive cubic lattice."""
import csv
from math import gcd, isqrt
from pathlib import Path
import sys

import numpy as np

from mobius_squares import archived
from rotation_scores import read
from scalar_ratios import powers


def representatives(p):
    """Minimum height, then minimum smaller coordinate, then lexicographic."""
    n = p//2
    log = np.full(p, -1, dtype=int)
    log[powers(p)] = np.arange(p-1) % n
    best = [None]*n
    N = isqrt(p)
    for v in range(1, N+1):
        inv = pow(v, -1, p)
        for u in range(1, N+1):
            if gcd(u, v) != 1:
                continue
            j = log[u*inv % p]
            key = max(u, v), min(u, v), u, v
            if best[j] is None or best[j] > key:
                best[j] = key
    if None in best:
        raise ArithmeticError("missing small representative")
    return [t[2:] for t in best]


def point(p, zeta, first, second):
    """Reduce the two cross products, then sign the numerator to lift zeta."""
    a, b = first
    c, d = second
    x, y = gcd(a, c), gcd(b, d)
    P, Q = b*c//(x*y), a*d//(x*y)
    if (P-zeta*Q) % p:
        P = -P
    if (P-zeta*Q) % p or gcd(P, Q) != 1:
        raise ValueError("the two units must be consecutive under cubic rotation")
    nu, rem = divmod(P*P+P*Q+Q*Q, p)
    if rem:
        raise ArithmeticError("nonintegral norm quotient")
    return x, y, P, Q, nu


def distinguished(K, p, mass):
    """Use exactly one index per partial orbit, with the same score convention."""
    n = p//2
    if n % 3:
        raise ValueError("no nontrivial cubic rotation")
    zeta = int(powers(p)[(p-1)//3])
    reps = representatives(p)
    J = isqrt(p)//2
    h = np.array([K < max(r) <= J for r in reps])
    # Step -n/3 in the sign quotient equals multiplication by zeta.
    step = n//3
    for orbit in range(step):
        members = [orbit, orbit+step, orbit+2*step]
        occ = int(h[members].sum())
        if occ not in (1, 2):
            continue
        i = next(i for i in members if h[i] == (occ == 1))
        first = reps[(i-step) % n]
        second = reps[(i+step) % n]
        yield (orbit, occ, i, *reps[i], *first, *second, *point(p, zeta, first, second),
               mass[members].mean()-mass[i])


def samples():
    """All archived all-pair lists with cubic rotations, then the separated grid."""
    for K, C in archived():
        p = len(C)
        if p % 6 == 1:
            g = powers(p)[:p//2]
            yield K, p, "clean", C[g]+C[-g]
    band, data = read()
    with Path(__file__).with_name("cubic_parallel.csv").open(newline="") as src:
        rows = list(csv.DictReader(src))
    if any(int(r["index"]) != i or int(r["band"]) != band.ravel()[i]
           for i, r in enumerate(rows)):
        raise ValueError("the two orientations of the anchor sample are misaligned")
    for name in ("axes", "distinct"):
        base = data[name].ravel()
        add = np.array([float(r[name+"_x256"]) for r in rows])
        yield 6, 1297, name+"_nonparallel", base
        yield 6, 1297, name, base+add


def profile(rows, p, cutoff=1):
    occ, P, Q, nu, w = (np.array([r[i] for r in rows]) for i in (1, 11, 12, 13, 14))
    u, v = w*(occ == 1), w*(occ == 2)
    a = np.bincount(nu, weights=abs(w))
    d = (np.outer(P, Q)-np.outer(Q, P))
    if np.any(d % p):
        raise ArithmeticError("nonintegral determinant index")
    near = abs(nu[:, None]-nu) <= cutoff
    aligned = abs(d//p) <= cutoff
    far = ~(near | aligned)
    same = u @ far @ u+v @ far @ v
    cross = 2*u @ far @ v
    lost = (u-v) @ (~far) @ (u-v)
    return (int((occ == 1).sum()), int((occ == 2).sum()), len(set(nu)), u.sum(), v.sum(),
            (u-v).sum(), a @ a, same, cross, lost, abs(w) @ (~far) @ abs(w))


def output(writer, details=False):
    if details:
        writer.writerow("K,p,list,orbit,occupancy,index,u,v,a,b,c,d,x,y,P,Q,nu,w_x256".split(","))
    else:
        writer.writerow(("K,p,list,single,missing,norms,L,R,L_minus_R,norm_square,"
                         "far_same,far_cross,near_signed,near_absolute").split(","))
    for K, p, label, mass in samples():
        rows = list(distinguished(K, p, mass))
        if details:
            if label == "distinct":
                for row in rows:
                    writer.writerow([K, p, label, *row[:-1], f"{row[-1]:.14g}"])
        else:
            profile_row = profile(rows, p)
            writer.writerow([K, p, label, *profile_row[:3], *(f"{v:.13g}" for v in profile_row[3:])])


if __name__ == "__main__":
    if sys.argv[1:] not in ([], ["--details"]):
        raise SystemExit("usage: orbit_norms.py [--details]")
    output(csv.writer(sys.stdout, lineterminator="\n"), bool(sys.argv[1:]))
