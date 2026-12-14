"""Pair-of-triples geometry in ORDERED_CORRECTION.md, using integer cuts.

The two measures in the product are one-member limiting densities.
The calculation does not measure frequency at a fixed gap.
"""
import numpy as np


def data(mesh):
    # Odd midpoint indices x,y with implicit denominator 2*mesh.
    if mesh % 1000:
        raise ValueError("use a multiple of 1000")
    g = mesh//500
    d = 2*mesh
    x = np.arange(99*g+1, d//3+1, 2, dtype=np.int64)[:, None]
    y = np.arange(d//4+1, d//2, 2, dtype=np.int64)[None, :]
    z = d-x-y
    old = ((y+3*x <= d-g) & (56*(x+y+g) <= 29*d)
           & (266*(4*y+x+g) <= 403*d) & (133*(7*y+4*x+4*g) <= 403*d))
    valid = (x <= y) & (y <= z) & (x+y >= d//2) & ~old
    i, j = np.nonzero(valid)
    x, y, z = x[i, 0], y[0, j], z[valid]
    weights = (4.*d)/(x*y*z)
    lo = y+g
    hi = np.minimum(np.minimum((997*g-x)//2, (1996*g-y-4*x)//2), 1997*g-y-5*x)
    active = (x+g <= y) & (y <= 390*g) & (lo <= hi)
    return (x, y, z), weights, lo, hi, active


def compatible(points, weights, lo, hi):
    """Mass of triples having at least one exponent in [lo,hi]."""
    levels = np.unique(np.concatenate(points))
    # For an interval in a sorted triple, the number of hits minus
    # the number of consecutive hit pairs is its nonempty indicator.
    a, b, c = [np.searchsorted(levels, p) for p in points]
    size = len(levels)
    table = np.zeros((size, size))
    for i, j, sign in ((a, a, 1), (b, b, 1), (c, c, 1), (a, b, -1), (b, c, -1)):
        np.add.at(table, (i, j), sign*weights)
    table = table[::-1].cumsum(axis=0)[::-1].cumsum(axis=1)
    left = np.searchsorted(levels, lo)
    right = np.searchsorted(levels, hi, side="right")-1
    ok = (lo <= hi) & (left < size) & (right >= 0)
    ans = np.zeros(lo.shape)
    ans[ok] = table[left[ok], right[ok]]
    return ans


def fraction(mesh):
    points, weights, lo, hi, active = data(mesh)
    mass = compatible(points, weights, lo[active], hi[active])
    total = weights.sum()
    return total, weights[active].sum()/total, (weights[active]*mass).sum()/total**2


if __name__ == "__main__":
    print("mesh,remaining_mass,possible_first_fraction,removed_pair_fraction")
    for n in (1000, 2000, 4000):
        print(n, *(f"{v:.9g}" for v in fraction(n)), sep=",")
