"""Outward enclosures for PRIME_TRIPLE.md. Run with Python 3 and NumPy."""
from fractions import Fraction as Q

import numpy as np

from largest_prime_bound import N, SCALE, ceildiv
from semiprime_pairing_bound import integral, log_lower, log_table


def bounds():
    # a = 3.501. All discontinuities of the mark count are mesh boundaries.
    assert N % 1000 == 0
    a = 3501*N//1000
    lo = log_table(3*N, False)
    hi = log_table(3*N, True)
    i = np.arange(3*N, 5*N, dtype=np.int64)
    t = i-N
    all_lo = N*lo[i-2*N]//(t+1)
    all_hi = ceildiv(N*hi[i+1-2*N], t)
    # log(a/N - 1 - a/i) on cells with at least one mark.
    one_lo = np.where(i >= a, N*lo[a-N-ceildiv(a*N, i)]//(t+1), 0)
    one_hi = np.where(i >= a, ceildiv(N*hi[a-N-a*N//(i+1)], t), 0)
    two_lo = np.where(i >= a, np.maximum(all_lo-one_hi, 0), 0)
    zero_hi = np.where(i < a, all_hi, 0)
    marks = integral(one_lo+2*two_lo)
    pos = integral(ceildiv(2*(6*N-i)*zero_hi+np.maximum(9*N-2*i, 0)*one_hi, 6*N))
    neg = integral((2*(i-3*N)*two_lo+np.maximum(2*i-9*N, 0)*one_lo)//(6*N))

    # Both log arguments are between 1 and 2.
    tail = Q(2, 37*3**37)*Q(9, 8)
    b = 4*log_lower(Q(4, 3))+2*log_lower(Q(1500, 1001))+6*tail
    l, H = Q("2.34734"), Q("3.26721")
    cap = b*(Q("0.40610")+Q("0.02001"))
    mixed = (l*marks-cap)/2
    correction = H*pos-l*neg+cap/2
    score = H*(1+Q("0.128767"))-l*Q("0.20456")+correction
    # A second count charges a triple with just one mark an extra 1/4.
    pos2 = integral(ceildiv(4*(6*N-i)*zero_hi+np.maximum(15*N-4*i, 0)*one_hi, 12*N))
    neg2 = integral((4*(i-3*N)*two_lo+np.maximum(4*i-15*N, 0)*one_lo)//(12*N))
    cap2 = b*(Q("0.42611")-integral(two_lo))
    corrected = H*pos2-l*neg2+cap/2+cap2/4
    improved = score-correction+corrected
    print("double lower, additional count upper", float(integral(two_lo)), float(cap2))
    print("adjusted positive, negative, correction, V, E-L", float(pos2), float(neg2),
          float(corrected), float(improved),
          float(Q("74.1907")+improved+H*(Q("0.02001")+Q("0.014892"))))
    assert integral(two_lo) > Q("0.12281") and cap2 < Q("1.95966")*Q("0.30330")
    assert pos2 < Q("0.043439") and neg2 > Q("0.098754")
    assert corrected < Q("0.47623") and improved < Q("3.68398")
    assert Q("74.1907")+improved+H*(Q("0.02001")+Q("0.014892")) < Q("77.98872")
    print("mark mass lower, positive upper, negative lower", float(marks), float(pos), float(neg))
    print("band upper, reversed count upper", float(b), float(cap))
    print("mixed lower, correction upper, score upper", float(mixed), float(correction), float(score))
    assert marks > Q("0.48212") and pos < Q("0.068753") and neg > Q("0.064943")
    assert b < Q("1.95966") and cap < Q("1.95966")*Q("0.42611")
    assert mixed > Q("0.14833") and correction < Q("0.48971")
    assert H-mixed < Q("3.11888")
    assert l*log_lower(Q(396, 101))-H+mixed > Q("0.08826")
    # The unobserved part of A has mass log((a-1)*99/101).
    h = log_lower(Q(2501*99, 1000*101))
    assert Q("0.8040529") < h*h and (h+2*tail)**2 < Q("0.8040530")
    print("unobserved semiprime mass, model change", float(h), float(h*h))
    assert H*(1+Q("0.128767")+Q("0.40610")-Q("0.16120"))-l*Q("0.20456") < Q("4.00789")
    assert score < Q("3.69746")
    assert Q("74.1907")+score+H*(Q("0.02001")+Q("0.014892")) < Q("78.0022")


if __name__ == "__main__":
    bounds()
