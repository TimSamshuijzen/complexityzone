"""Exponent tests for GROUPED_FACTORS.md.

All exact examples use thousandths. The numerical integration uses
independent one-integer measures on the two ordered triples.
"""
from itertools import combinations, permutations, product


def routes(x, y, z, u):
    """The guaranteed (unrounded) region at g=.001."""
    base = x+1 <= u and 2*u+y+2*z <= 997
    p = base and 2*u+5*y+2*z <= 1997
    m = (base and max(x, y, z) <= 400 and 2*u+x+4*y+3*z <= 1996
         and u+x+5*y+2*z <= 1997)
    return p, m


def plans(core, opposite, lower=True):
    """List all successful assignments when each factor exceeds the tiny cutoff.

    The output records lengths and group sizes. Repeated lengths stand
    for different labeled factors, even if they have the same size.
    """
    for labels in product(range(3), repeat=len(core)):
        x, y, z = (sum(c for c, j in zip(core, labels) if j == i) for i in range(3))
        for size in range(1, len(opposite)+1):
            for subset in combinations(opposite, size):
                u = sum(subset)
                p, m = routes(x, y, z, u)
                if p or (lower and m):
                    yield x, y, z, u, labels.count(0), size


def triple(points):
    """Jacobian times limiting measure under a map from the unit square."""
    import numpy as np
    x = .099+(1/3-.099)*points[:, 0]
    low, high = np.maximum(x, .5-x), (1-x)/2
    y = low+(high-low)*points[:, 1]
    z = 1-x-y
    removed = ((y+3*x <= .999) & (x+y <= 29/56-.001) & (4*y+x <= 403/266-.001)
               & (7*y/4+x <= 403/532-.001))
    mass = (1/3-.099)*(high-low)/(x*y*z)
    return (x, y, z), np.where(removed, 0., mass)


def hits(first, second):
    """Old rule, P rule alone, and union for one orientation."""
    import numpy as np
    x, y, r = first
    # The new rule also tests a prime other than the largest.
    old = np.zeros_like(x, dtype=bool)
    for u in second:
        old |= ((x+.001 <= y) & (y <= .390) & (y+.001 <= u)
                & (2*u+x <= .997) & (2*u+y+4*x <= 1.996) & (u+y+5*x <= 1.997))
    p = np.zeros_like(old)
    m = np.zeros_like(old)
    for i, j in ((x, y), (x, r), (y, r)):
        # In a supported triple the primes are distinct roles, and the
        # product of any two has exponent >=.5. Hence the witness is one
        # prime and each of the two remaining primes needs its own slot.
        for a, b, c in permutations((i, j, 0.)):
            lo = a+.001
            hi = (.997-b-2*c)/2
            ep = np.minimum(hi, (1.997-5*b-2*c)/2)
            em = np.minimum(np.minimum(hi, (1.996-a-4*b-3*c)/2), 1.997-a-5*b-2*c)
            for u in second:
                p |= (lo <= u) & (u <= ep)
                m |= (j <= .4) & (lo <= u) & (u <= em)
    return old, p, p | m


def fractions(power):
    """Fixed Sobol points. No fixed-gap data enter this calculation."""
    import numpy as np
    from scipy.stats import qmc
    engine = qmc.Sobol(4, scramble=False)
    totals = np.zeros(6)
    batch = 2**min(15, power)
    for _ in range(2**power//batch):
        xy = engine.random(batch)
        first, m = triple(xy[:, :2])
        second, n = triple(xy[:, 2:])
        old, p, both = hits(first, second)
        rev = hits(second, first)[1]
        wt = m*n
        totals += [wt.sum(), *(wt[h].sum() for h in (old, p, both, both & rev, both | rev))]
    return totals[0]/2**power, *(totals[1:]/totals[0])


if __name__ == "__main__":
    print("log2_size,mass,old,p_forward,forward,overlap,union")
    for power in (16, 18, 20):
        print(power, *(f"{v:.9g}" for v in fractions(power)), sep=",")
