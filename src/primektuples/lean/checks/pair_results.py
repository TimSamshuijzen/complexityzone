"""Finite sanity checks for transfer/PAIR_RESULTS.md. No extrapolation."""
from math import fsum, isqrt, log, prod
from sys import argv

C2 = 0.6601618158468696


def table(limit):
    least = list(range(limit + 1))
    for p in range(2, isqrt(limit) + 1):
        if least[p] == p:
            for n in range(p*p, limit + 1, p):
                if least[n] == n:
                    least[n] = p
    return least


def factors(n, least):
    out = []
    while n > 1:
        out.append(least[n])
        n //= least[n]
    return out


def root(x, k):
    r = int(x**(1/k))
    while r**k > x:
        r -= 1
    while (r+1)**k <= x:
        r += 1
    return r


def rough(x, h, least):
    u = root(x, 8)
    z = root(x+h, 5)+1
    assert (z-1)**5 <= x+h < z**5
    prices = [0.0, 0.0]
    kept = [0, 0]
    good = 0
    for n in range(2, x+1):
        if min(least[n], least[n+h]) <= min(u, z):
            continue
        members = [factors(m, least) for m in (n, n+h)]
        if min(a[0] for a in members) > z:
            assert max(map(len, members)) <= 4
        if min(a[0] for a in members) <= u:
            continue
        good += all(len(set(a)) == len(a) <= 3 for a in members)
        for i, a in enumerate(members):
            charge = fsum(3/8-log(p)/log(x) for p in set(a) if p**8 <= x**3)
            prices[i] += charge
            if len(set(a)) == len(a) >= 4:
                assert charge >= 0.5-log(1+h/x)/log(x)-1e-12
            kept[i] += 1
    expected = (x+1)*prod(1-len({0, h % p})/p for p in range(2, u+1) if least[p] == p)
    assert kept[0] == kept[1] and good <= kept[0]
    return [v/expected for v in (kept[0], *prices, good)]


def short(x, least):
    H = int(2*log(x))
    primes = {n for n in range(3, x+1) if least[n] == n}
    total = sum(2*(H-d)*sum(least[n+d] == n+d for n in primes)
                for d in range(2, H, 2))
    hits = [0]*(x+H)
    for n in primes:
        for i in range(H):
            hits[n+i] += 1
    diag = H*len(primes)
    assert diag**2 <= (x+H)*sum(v*v for v in hits) <= (x+H)*(diag+total)
    return total*log(x)**2/x/H**2


def mobius_parts(x, m, least, s):
    a = factors(m, least)
    if a[0]**s <= x or len(set(a)) != len(a):
        return None
    divisors = [(1, 1)]
    for p in a:
        divisors += [(d*p, -sign) for d, sign in divisors]
    values = [[], []]
    for d, sign in divisors:
        values[d**100 > x**49].append(sign*log(m//d))
    return list(map(fsum, values))


def signed(x, s, least):
    tail, rest = [], []
    expected = fsum(log(n)*log(n+2) for n in range(x+1, 2*x+1)
                    if least[n] == n and least[n+2] == n+2)
    for n in range(x+1, 2*x+1):
        a = mobius_parts(x, n, least, s)
        if a is None:
            continue
        b = mobius_parts(x, n+2, least, s)
        if b is not None:
            tail.append(a[1]*b[1])
            rest.append(a[0]*b[0]+a[0]*b[1]+a[1]*b[0])
    t, r = fsum(tail), fsum(rest)
    assert abs(t+r-expected) < 1e-11*x
    return t/x, r/x, abs(t/x)+abs(r/x-2*C2)


if __name__ == "__main__":
    for x in map(int, argv[1:] or [10000, 100000]):
        assert x >= 100
        least = table(2*x+2)
        for h in (2, 6):
            print(x, "gap", h, "sifted, costs, good / prediction",
                  *(f"{v:.6f}" for v in rough(x, h, least)))
        print(x, "short mean", f"{short(x, least):.6f}")
        for s in (3, 10, 30):
            print(x, "s", s, "tail, rest, error / X",
                  *(f"{v:.6f}" for v in signed(x, s, least)))
