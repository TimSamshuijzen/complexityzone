"""Finite residue and window checks for SHORT_DETERMINANTS.md."""
from fractions import Fraction as Q
from math import gcd, isqrt, prod


def primes(n):
    return [p for p in range(2, n+1)
            if all(p % d for d in range(2, isqrt(p)+1))]


def local(r, h):
    if h % r == 0:
        return Q(r, r-2)
    return 1-Q(2, (r-1)*(r-2))


def local_counts():
    # b ranges over units. Condition first on p and p' being units,
    # then compare m avoiding the two forbidden classes with the model.
    for r in primes(31)[1:]:
        assert sum(local(r, h) for h in range(r)) == r
        for h in range(r):
            pairs = triples = 0
            for b in range(1, r):
                for p in range(1, r):
                    y = (p+2*b*h) % r
                    if y:
                        pairs += 1
                        triples += sum(m*p % r != 2 and m*y % r != 2
                                       for m in range(1, r))
            prime_factor = Q(pairs*r, (r-1)**3)
            residual = Q(triples*(r-1), pairs*(r-2)**2)
            assert prime_factor*residual == local(r, h)
            if r == 3:
                assert bool(triples) == (h == 0)
    print("Local prime-pair and two-residual factors verified through 31.")


def ramanujan():
    ps = primes(110)
    for d in range(1, 110):
        rs = [p for p in ps if d % p == 0]
        if prod(rs) != d:
            continue
        cs = [prod(r-1 if u % r == 0 else -1 for r in rs) for u in range(d)]
        for t in range(2, 60, 2):
            for p in (127, 131):
                total = sum(c for u, c in enumerate(cs) if gcd(p+t*u, t*d) == 1)
                assert total == int(gcd(t, d) == 1)
    print("Restricted Ramanujan sums verified for squarefree d below 110.")


def simultaneous_labels():
    # Test the CRT density once two genuine divisibility labels are fixed.
    # The unrestricted reciprocal sum of the signed coefficients is zero.
    b, x, y, t, u = 5, 37, 47, 67, 97
    assert all(p in primes(100) for p in (x, y, t, u))
    labels = (7, 11)
    ds = (7, 11, 13, 17, 19, 23)
    gamma = {d: Q((-1)**i) for i, d in enumerate(ds)}
    gamma[1] = -sum(c/d for d, c in gamma.items())
    assert sum(c/d for d, c in gamma.items()) == 0
    true = allowed = Q(0)
    for d, c in gamma.items():
        for e, v in gamma.items():
            mods = (b, *labels, d, e)
            ends = (x, x, y, t, u)
            # Directly enumerate each local solution count in one period.
            density = Q(1)
            for r in set(mods)-{1}:
                roots = sum(all((m*p-2) % r == 0
                                for p, q in zip(ends, mods) if q == r)
                            for m in range(r))
                density *= Q(roots, r)
            compatible = gcd(d, e) == gcd(d*e, prod(labels)) == 1
            expected = Q(1, prod(mods)) if compatible else Q(0)
            assert density == expected
            true += density*c*v
            if compatible:
                allowed += Q(c*v, d*e)
    assert true*b*prod(labels) == allowed
    assert allowed != 0  # Coprimality exclusions matter at finite scale.
    for delta, eta in ((184, 202), (202, 193), (0, 294), (404, 92)):
        assert delta+2*eta == 588
        assert Q(delta+2*eta, 1000)+4*Q(2, 10000) < Q(590, 1000)
    print("Two marked labels, coprimality errors and level budgets verified.")


def triangular():
    rs = primes(41)[1:]
    constant = prod(local(r, 1) for r in rs if r > 3)
    gs = {1: Q(1)}
    for r in rs[1:]:
        gs.update({d*r: w*Q(2, r-3) for d, w in gs.items()})
    assert constant*sum(w/d for d, w in gs.items()) == 1
    for k in (1, 3, 5, 6, 20, 33, 99, 122, 777):
        direct = sum(2*(k-h)*prod(local(r, h) for r in rs) for h in range(1, k))
        switch = Q(0)
        for d, w in gs.items():
            n = (k-1)//(3*d)
            mass = 2*k*n - 3*d*n*(n+1)
            assert abs(Q(mass, k*k)-Q(1, 3*d)) <= Q(1, k)
            switch += w*mass
        assert direct == 3*constant*switch
    print("Triangular divisor expansion checked including nonmultiples of 3.")


def windows():
    # Toy prime products. The exact test requires a prescribed a and
    # either two or three further primes above the small-prime cutoff.
    ps = set(primes(4500))
    c, lam = Q(11, 50), Q(3, 701)
    rows = []
    for b in (7, 11):
        for m in (23*29*31, 31*37*41, 43*47*53):
            w, z = [], []
            for p in range(101, 4500, 2):
                if (m*p-2) % b:
                    continue
                u = (m*p-2)//b
                aa = [a for a in (13, 17, 19) if u % a == 0]
                hit = 0
                rough = p in ps and gcd(u, 15) == 1
                if rough:
                    for a in aa:
                        n, j, count = u//a, 2, 0
                        while j*j <= n:
                            while n % j == 0:
                                n //= j
                                count += 1
                            j += 1
                        hit += int(count + int(n > 1) in (2, 3))
                w.append(hit)
                z.append(Q(len(aa)*int(rough), 3))
            rows.append((w, z))
    assert sum(sum(w) for w, _ in rows) > 10
    for k in (1, 4, 17, 37):
        T = sum(len(w)+k-1 for w, _ in rows)
        D = lam*T/k
        F, Z, H = [], [], Q(0)
        J = mixed = reference = diag = cross = signed = Q(0)
        for w, z in rows:
            u = [c*x/(lam*T) for x in z]
            H += lam*sum(w)
            diag += lam*D*sum(a*a for a in w)
            cross += lam*D*sum(a*y for a, y in zip(w, u))
            for end in range(len(w)+k-1):
                window = slice(max(0, end-k+1), end+1)
                F.append(D*sum(w[window]))
                Z.append(D*sum(u[window]))
            for i, x in enumerate(w):
                for h in range(1, min(k, len(w)-i)):
                    j = i+h
                    weight = lam*D*Q(k-h, k)
                    J += 2*weight*x*w[j]
                    mixed += weight*(x*u[j]+w[j]*u[i])
                    reference += 2*weight*u[i]*u[j]
                    signed += 2*weight*(x-u[i])*(w[j]-u[j])
                    if x*w[j]:
                        assert h % 3 == 0
        assert len(F) == T and sum(F)/T == H
        assert sum(x*x for x in F)/T == J+diag
        assert sum(x*y for x, y in zip(F, Z))/T == mixed+cross
        assert (mixed+cross-c*H)**2 <= (J+diag)*sum((y-c)**2 for y in Z)/T
        assert signed == J-2*mixed+reference
        # Pair-weighted window deviations, with and without the endpoints.
        joint = Q(0)
        removed = Q(0)
        max_entry = D*max(max(u) for _, u in rows)*c/(lam*T)
        for w, z in rows:
            u = [c*x/(lam*T) for x in z]
            for end in range(len(w)+k-1):
                window = slice(max(0, end-k+1), end+1)
                entries = [(x, y) for x, y in zip(w[window], u[window]) if x]
                dev = D*sum(u[window])-c
                for i, (x, y) in enumerate(entries):
                    for a, b in entries[i+1:]:
                        joint += 2*D*D*x*a*abs(dev)
                        removed += 2*D*D*x*a*abs(dev-D*(y+b))
        assert joint**2 <= sum(x**4 for x in F)*sum((y-c)**2 for y in Z)
        assert abs(removed-joint) <= 2*J*T*max_entry
    assert J > 0
    print("Padded windows, genuine pair support and signed subtraction verified.")


if __name__ == "__main__":
    local_counts()
    ramanujan()
    simultaneous_labels()
    triangular()
    windows()
    h, c, q = Q(31388, 100000), Q(22, 100), Q(829, 100000)
    assert (h-c)**2-Q(165, 100000)*h > q
    assert q+2*c*h-c*c == Q(979972, 10000000) < Q(98, 1000)
    print("The 0.00829 sufficient threshold is valid.")
