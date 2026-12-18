"""Integer and rational certificates for the estimates in SINGLE_HIT.md."""
from fractions import Fraction as Q
from itertools import product
from math import comb, prod

from test_band_correlation import LOW, Z, log_bounds
from test_factor_contrast import MIN, RATIO, exact_jf
from test_parity_sieve import X, prime

LIMIT = Q('92.7')
OMEGA = Q('.5615')


def buchstab():
    """Panel upper bounds for omega on [1,6], in units of 1/scale."""
    size, scale = 30000, 10**11
    panels = [0]*(6*size+1)
    total = 0
    for j in range(size, 6*size+1):
        # Integrate only as far as the left endpoint minus one.
        if j > 2*size:
            total += panels[j-size-1]
        panels[j] = (size*scale+total+j-1)//j
        if j >= 2*size:
            panels[j] += (scale+2*size-1)//(2*size)
    bound = Q(max(panels[5*size:]), scale)
    assert bound < OMEGA
    print('Buchstab upper bound on [5,6]', float(bound))


def support():
    for k in range(1, 10):
        for n in range(k+1):
            if LOW*n+MIN*(k-n) > Q('.596') or n == k and n*Z < Q('.593'):
                continue
            assert n <= 3
            if n and k >= 4:
                assert LOW+3*Q('.135') > Q('.596')
            pairs = comb(n, 2)
            assert int(n == 1 and k >= 4) == n*(k >= 4)-2*pairs*(k == 4)
            assert int(n >= 2) == pairs*((k == 4)+(k == 3)*(Q(1, 3) if n == 3 else 1))
            assert (n == 0)+(n == 1 and k <= 3)+(n == 1 and k >= 4)+(n >= 2) == 1


def levels():
    for p, q, n in product([Q('.205'), Q('.206')], [Q('.23'), Q('.24')],
                           [MIN, Q('.135')]):
        level = Q(1, 2)-p-q/2
        assert Q('.174') <= level <= Q('.18') < p
        gap = Q('.0001')
        h, k = n-gap/2, level-gap
        assert 0 < h < min(n, k) and 2*Q('.07') < k < 3*Q('.07')
        assert 2*n+q+2*(p+k-h) < 1 and 2*n+5*q+2*(p+k-h) < 2
    mean = Q('.177')
    var = (Q('.001')**2+Q('.005')**2)/12
    ratio = Q('1.06')/Q('1.0049')*Q('.30471')*Q(51, 2)*2/mean*(
        1+var/(mean*Q('.174')))
    assert ratio < LIMIT
    print('Comparison factor', float(ratio))


def residual(x):
    return log_bounds(Q(x)/MIN-1, 35)


def bounds():
    g0, g1 = log_bounds(Z/LOW)
    assert Q('.03614') < g0 < g1 < Q('.03615')
    assert Q('.19642') < (Z-LOW)/g1 < (Z-LOW)/g0 < Q('.19645')
    cmin = 1-Q('.001')/log_bounds(Q(202,201))[0]-Q('.001')/log_bounds(Q(204,203))[0]
    cmax = 1-Q('.001')/log_bounds(Q(202,201))[1]-Q('.001')/log_bounds(Q(204,203))[1]
    assert Q('.595') < cmin < cmax < Q('.59501')
    assert cmax-Q('.19642') < Q('.39859')
    assert Q('.2021') < cmin-2*Q('.19645') < cmax-2*Q('.19642') < Q('.20217')
    dl, dr = Q('.594')-Z, Q('.596')-LOW
    zl, zr = dl-Z, dr-LOW
    assert 5*MIN < dl < dr < 6*MIN and 2*MIN < zl < zr < 3*MIN
    # Signs of D^2 v', D^3 v'', z^2 w' and z^3 w''.
    r = dl/(dl-MIN)
    assert r < 1+residual(dl)[0]
    assert 2*(1+residual(dl)[0])-2*r-r*r > 0
    assert residual(zr)[1] < zr/(zr-MIN)
    assert (1+residual('.39859')[0])/Q('.39859') > Q('6.246')
    assert residual(zl)[0]/zl > Q('2.567')
    assert residual(zr)[0]/zr > Q('2.968')
    assert Q('2.567')+Q('.401')*(Q('.2021')-zl)/(zr-zl) > Q('2.767')
    assert residual('.20217')[1]/Q('.20217') < Q('2.788')
    raw = LIMIT*Q('.03615')*(OMEGA/MIN-Q('6.246'))
    single = raw-LIMIT*Q('.03614')**2*Q('2.767')
    repeated4 = LIMIT*Q('.03615')**2/2*Q('2.788')
    assert Q('.00499') < 3*Z-cmax < 3*Z-Q('.594') < Z-LOW
    triangle = Q('.00499')**2/(4*Z**2)
    repeated3 = RATIO*(5*Q('.03615')**2/2-(5-1/(3*zl))*triangle)
    assert single < Q('4.393') and repeated4 < Q('.169') and repeated3 < Q('.763')
    print('Tagged, single, repeated with k=3 and k=4',
          *map(float, (raw, single, repeated3, repeated4)))


def semiprimes():
    # U <= V and U + V = D. If U is below the band then V > Z.
    d = Q('.594')-Z
    assert d-LOW == Q('.2011') > Z
    assert Q('.594')-2*Z-LOW == Q('.0011')
    assert Q('.596')-2*Z-LOW == Q('.0031')
    area = (Q('.505')*Q('.0031')**2+Q('.495')*Q('.0011')**2)/4
    above = RATIO*area/(LOW*Z**2)
    assert above < Q('.049')
    # Unbalanced semiprimes with a short factor. The moving piece
    # of the endpoint contributes a triangular area.
    floor = Q('.0755')
    height = (Q('.42')-LOW)/3-floor
    width = Q('.42')-3*floor-LOW
    assert (height, width) == (Q('.0002'), Q('.0006'))
    assert MIN < floor < floor+height < d/2
    short = LIMIT*(Q('.03615')*(floor-MIN)+height*width/(2*LOW))/(MIN*(d-MIN))
    assert short < Q('.310')
    assert Q('4.393')+Q('.049')+Q('.310') == Q('4.752')
    print('Semiprime with short factor', float(short))
    ratio = LOW*(d-MIN)/(MIN*(d-LOW))
    model = Q('.03615')*(1+log_bounds(ratio, 35)[1])/d
    assert model < Q('.224')
    assert Q('.367')-Q('.049') == Q('.318') == Q('.224')+Q('.094')
    assert Q('.904')-Q('.049')-Q('.224')-Q('.63') == Q('.001')
    print('Two primes above band, remaining comparison mean', float(above), float(model))


def rough():
    d0, d1 = Q('.217'), Q('.219')
    assert 2*MIN < d0 < d1 < 3*MIN
    assert residual(d1)[1] < d1/(d1-MIN)
    assert 2*residual(d0)[0]/d0 > Q('6.1979')
    assert 2*residual(d1)[0]/d1 > Q('6.2675')
    assert 2/d0 < Q('9.2166') and 2/d1 < Q('9.1325')
    assert Q('.54')*Q('6.1979')+Q('.46')*Q('6.2675') > Q('6.229')
    assert Q('.54')*Q('9.2166')+Q('.46')*Q('9.1325') < Q('9.178')
    assert Q('6.229')-Q('.763')-Q('.169') == Q('5.297')
    assert Q('5.297')-Q('4.393') == Q('.904')
    assert Q('4.393')+Q('.367') == Q('4.76')
    assert Q('5.297')-Q('4.76') == Q('.537')


def samples():
    # Test the original mesh and every prime factor, using integer powers.
    a, b = 10501, 11617
    assert prime(a) and X**201 < a**1000 < X**202
    assert prime(b) and X**203 < b**1000 < X**204
    rows = [
        (12611, 40961, 130201, 760183, (31, 643, 2609, 8059), 'S'),
        (12619, 45979, 111667, 880027, (31, 8353, 1804997), 'H0'),
        (12601, 41189, 102679, 1100381, (9907, 48522611), 'H prime'),
        (12601, 41203, 115783, 926851, (107, 7507, 568609), 'H unbalanced'),
        (12671, 58043, 148781, 478871, (73, 97, 7433, 8161), 'R4'),
    ]
    for p, q, j, f, factors, expected in rows:
        assert prime(p) and prime(q) and exact_jf(p, q, j, f)
        c = prod(factors)
        assert a*b*c+2 == p*q*j*f
        assert all(prime(r) and r**150 > X**11 for r in factors)
        assert len(set(factors)) == len(factors)
        hits = {r for r in factors if r**500 > 10**1929 and r**5 <= X}
        k, n = len(factors), len(hits)
        assert int(n == 1 and k >= 4) == n*(k >= 4)-2*comb(n, 2)*(k == 4)
        if n == 2 and k == 4:
            case = 'R4'
        else:
            assert n == 1
            ell, = hits
            s = min(set(factors)-hits)
            if k >= 4:
                case = 'S'
            elif k == 2:
                case = 'H prime'
            else:
                assert s**500 <= 10**1929
                short = s**2000 <= X**151 or s**150*ell**50 <= X**21
                case = 'H0' if short else 'H unbalanced'
        assert case == expected
        print(c, case)


if __name__ == '__main__':
    buchstab()
    support()
    levels()
    bounds()
    semiprimes()
    rough()
    samples()
    print('Checked the single-hit estimates.')
