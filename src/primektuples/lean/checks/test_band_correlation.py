"""Exact finite checks for BAND_CORRELATION.md. No fitted sieve coefficients."""
from fractions import Fraction as Q
from math import gcd, prod
from test_parity_sieve import prime, subsets, witnesses

B = (7307, 8009, 9001)
small = (3, 5, 7, 11, 13)
Z = Q(1, 5)
LOW = Q(1929, 10000)
LEVEL = Q(42, 100)


def log_bounds(q, n=12):
    """Enclose log(q) by summing the atanh series for (q-1)/(q+1)."""
    t = (q-1)/(q+1)
    assert 0 < t < 1
    lower = sum(2*t**(2*i+1)/(2*i+1) for i in range(n))
    upper = lower+2*t**(2*n+1)/((2*n+1)*(1-t*t))
    return lower, upper


def constants():
    assert 2*log_bounds(LEVEL/LOW-1)[1]/LEVEL-Q(45,100) < Q(328,1000)
    assert (1+log_bounds(Q(198,100))[1])/Q(594,1000) < Q(2834,1000)
    assert (LEVEL-LOW)/2 == Q(11355,100000)
    assert Q(406,1000)+Q(593,1000) < 1
    assert 3*LOW > LEVEL and 2*Z < LEVEL
    assert Q(1,100)/log_bounds(Q(101,100))[1] > Q(10049,10000)
    for l,r,limit in [(205,206,20549),(230,240,23490),(250,260,25490)]:
        assert Q(r-l,1000)/log_bounds(Q(r,l))[1] > Q(limit,100000)
    assert log_bounds(Q(26,25))[0] > Q(2,51)
    z = Q(595,10000)
    v = (Q(1,1000)**2 + Q(1,100)**2)/12
    a = 2/z*(1+v/(z*Q(54,1000)))
    ratio = Q(106,100)/Q(10049,10000)*Q(30471,100000)*Q(51,2)*a
    assert ratio < Q(553,2)
    assert Q(553,2)*Q(328,1000) < 91
    assert Q(553,2)*(Q(2834,1000)-Q(45,100))+Q(45,100) < 660
    lo, hi = log_bounds(Q(11,10))
    assert Q(4538,10000) < 2*lo/LEVEL < 2*hi/LEVEL < Q(453858,1000000)
    assert log_bounds(Q(200000,199971))[1] < Q(15,100000)
    assert Q(553,2)*(Q(58,1000000)+2*Q(15,100000)/Q(22,100)) < Q(394,1000)
    print('Upper comparison for mass ratio:', float(ratio))


def parity_model():
    # The unadjusted hit probabilities for the primes are 1/p.
    # Enumerate both sources of hits and verify the joint probabilities.
    tests = (3,5,7,11)
    def prob(S, density):
        return prod(density(p) if p in S else 1-density(p) for p in tests)

    P = subsets(tests)
    joint = {d:Q(0) for d in P}
    for actual in P:
        x = prob(actual,lambda p: Q(1,p))
        for extra in P:
            y = prob(extra,lambda p: Q(1,(p-1)**2))
            joint[actual|extra] += x*y
    for target in P:
        hit = sum(x for d,x in joint.items() if target<=d)
        assert hit == prod(Q(1,p-1) for p in target)

    # Deleting any part of the top band only loses one term per modulus.
    band = {7,11}
    for banned in subsets(band):
        for d in P:
            if len(d & band) > 1:
                continue
            hits = sum(x for pattern,x in joint.items() if d<=pattern-banned)
            model = prod(Q(1,p-1) for p in d)
            assert hits-model == -len(d & banned)*model


def fibers():
    for p in B:
        assert prime(p) and 10**1929 < p**500 and p**5 <= 10**20
    # Deliberately allow a different negative coefficient for every
    # small radical. Test a pattern permitting simultaneous band hits.
    def F(p,s):
        return (s+2*p)%13-7

    N = 10**9
    for pat in subsets(small):
        s = prod(pat)
        f = {p:F(p,s) for p in B}
        cap = -min(sum(f[p] for p in H) for H in subsets(B))
        assert cap == sum(max(-v,0) for v in f.values())
        counts = {}
        for p in B:
            assert gcd(s,p)==1
            # Exact-multiple counting with all missing small primes excluded.
            counts[p] = sum((-1)**len(h)*(N//(s*p*prod(h)))
                            for h in subsets(set(small)-pat))
            assert 0 <= counts[p] <= N//(s*p)
        neg = sum(counts[p]*max(-f[p],0) for p in B)
        assert neg <= cap*Q(N,s*min(B))

    for c in witnesses()+[prod(B), 3*B[0]*B[2], 7*13*B[1], 3*5*7]:
        s = prod(p for p in small if c%p==0)
        H = {p for p in B if c%p==0}
        # Recover an arbitrary affine score by summing over small divisors.
        def coeff(t,p):
            return sum((-1)**len(h)*F(p,prod(t-h)) for h in subsets(t))
        direct = sum(coeff(t,p) for t in subsets(small) if c%prod(t)==0 for p in H)
        assert direct == sum(F(p,s) for p in H)


def reverse():
    # Enumerate the allowed c residue classes over a complete 2*r*k block.
    for r in (1,3,7,15,21):
        for k in (1,3,5,11,15,55):
            N = 2*r*k
            count = sum(c%r==0 and c%2==1 and gcd(c,k)==1 for c in range(1,N+1))
            phi = sum(gcd(a,k)==1 for a in range(1,k+1))
            assert count == (phi if gcd(r,k)==1 else 0)
            for a in (2,7):
                if gcd(a,k) == 1:
                    n = sum(c%r==0 and c%2==1 and (a*c+2)%k==0 for c in range(1,N+1))
                    assert n*phi == count


if __name__ == '__main__':
    constants()
    parity_model()
    fibers()
    reverse()
    print('Verified the model, negative contributions and reverse densities.')
