"""Geometric constants for THREE_PRIME_REGION.md and FIVE_PRIMES.md.

The triple integral is for one integer. It is not a prediction used
as an input for the two-member correlation estimate.
"""
from itertools import combinations
from math import log, prod

from quarter_factors import integrate


def area(lo, hi, lower, upper, order=16):
    """Integrate 1/(xy) and 1/(xy(1-x-y)) between piecewise linear limits."""
    cuts = {lo, hi}
    for (a, b), (c, d) in combinations(lower+upper, 2):
        if b != d:
            x = (c-a)/(b-d)
            if lo < x < hi:
                cuts.add(x)
    cuts = sorted(cuts)

    def column(x, triple):
        l = max(a+b*x for a, b in lower)
        r = min(a+b*x for a, b in upper)
        if r <= l:
            return 0.
        if triple:
            return log(r*(1-x-l)/(l*(1-x-r)))/(x*(1-x))
        return log(r/l)/x

    return tuple(sum(integrate(lambda x: column(x, triple), a, b, order)
                     for a, b in zip(cuts, cuts[1:])) for triple in (False, True))


def polygon(g=.001, order=16):
    return area(.16, .25, [(.5, -1)],
                [(1-g, -3), (29/56-g, -1), ((403/266-g)/4, -.25),
                 (4*(403/532-g)/7, -4/7)], order)


def supported(delta=.099, order=16):
    return area(delta, 1/3, [(0., 1), (.5, -1)], [(.5, -.5)], order)


def marked_box(order=16):
    return area(.199, .2, [(.301, 0)], [(.302, 0)], order)


def bounds():
    # Coefficients multiply the singular series times X / log(X)^2.
    harmonic = prod([log(.2/.199), log(.302/.301)])
    high = (2*harmonic/.097)**2
    return high/25, high


def fixed_triple(order=16):
    return area(.303, .304, [(.331, 0)], [(.333, 0)], order)


def five_primes():
    """Lower bound for ≤6, upper bound for a prime, and the log model."""
    c = fixed_triple()[1]
    h, full = marked_box()
    high = 2*c*h/.095
    return high/4, high, c*full

if __name__ == "__main__":
    print("order,harmonic,removed_triples,all_supported_triples,one_member_fraction")
    for n in (4, 8, 16, 32):
        h, t = polygon(order=n)
        all_t = supported(order=n)[1]
        print(n, *(f"{v:.14g}" for v in (h, t, all_t, t/all_t)), sep=",")
    print("marked_box_harmonic,marked_box_triples,lower_seven,upper_one")
    print(*(f"{v:.14g}" for v in (*marked_box(), *bounds())), sep=",")
    print("triple_constant,lower_six,upper_one,log_model")
    print(*(f"{v:.14g}" for v in (fixed_triple()[1], *five_primes())), sep=",")
