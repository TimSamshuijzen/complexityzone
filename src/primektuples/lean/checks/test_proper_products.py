"""Check the exact divisor partition and the gap-two determinant sum."""
from functools import lru_cache
from itertools import product
from math import log, prod
import unittest

from test_mixed import factors


@lru_cache(maxsize=None)
def squarefree_divisors(n):
    ds = [(1, 1)]
    for p in set(factors(n)):
        ds += [(p*d, -sign) for d, sign in ds]
    return ds


def split(members, r, q):
    assert q >= r*r
    full = small = tail = 0.
    strips = [0.]*len(members)
    overlaps = [0.]*len(members)
    for indices in product(*(squarefree_divisors(m) for m in members)):
        ds, signs = zip(*indices)
        weight = prod(signs)*prod(log(m//d) for m, d in zip(members, ds))
        p = prod(ds)
        full += weight
        if p <= q:
            small += weight
        for i, d in enumerate(ds):
            if p//d <= r:
                strips[i] += weight
                if p <= q:
                    overlaps[i] += weight
        if p > q and min(p//d for d in ds) > r:
            if weight:
                assert sum(1 < d < m for m, d in zip(members, ds)) >= 2
            tail += weight
    return full, small+sum(strips)-sum(overlaps)+tail, tail


def retained(n, y):
    fs = factors(n)+factors(n+2)
    return min(fs) > y and len(fs) == len(set(fs))


def determinant(x, y, r, q):
    # Enumerate ad first and then c | ad+2. No calls to the divisor partition.
    total = 0.
    positive = negative = 0
    for a in range(y+1, 2*x//(r+1)+1):
        for d in range(max(x//a, r)+1, 2*x//a+1):
            n = a*d
            if not retained(n, y):
                continue
            for c in range(y+1, (n+2)//(r+1)+1):
                e, rem = divmod(n+2, c)
                if rem or d*e <= q:
                    continue
                sign = (-1)**(len(factors(d))+len(factors(e)))
                total += sign*log(a)*log(c)
                positive += sign == 1
                negative += sign == -1
    return total, positive, negative


class ProductTests(unittest.TestCase):
    def test_partition(self):
        for h in ((0, 2), (0, 2, 6), (0, 2, 6, 8)):
            for n in range(10, 80):
                members = [n+i for i in h]
                fs = [set(factors(m)) for m in members]
                expected = prod(log(min(f)) if len(f) == 1 else 0 for f in fs)
                for r, q in ((1, 1), (3, 10), (6, 36)):
                    full, summed, _ = split(members, r, q)
                    self.assertAlmostEqual(full, summed, places=9)
                    self.assertAlmostEqual(full, expected, places=9)

    def test_determinant(self):
        for x, y, r, q in ((500, 2, 6, 68), (1500, 3, 7, 111)):
            direct = sum(split((n, n+2), r, q)[2] for n in range(x+1, 2*x+1)
                         if retained(n, y))
            result, positive, negative = determinant(x, y, r, q)
            self.assertGreater(min(positive, negative), 0)
            self.assertAlmostEqual(result, direct, places=9)


if __name__ == "__main__":
    unittest.main()
