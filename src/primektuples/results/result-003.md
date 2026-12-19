I made progress on the signed excess, but **the full upper bound of \(0.96530059\) remains unproved**.

The key was to retain the actual inverse of each prime modulo every preceding prime through \(X^{1/6}\), averaging only the remaining residues.

This gives an exact decomposition
\[
\mathcal E_2(X)=E_6(X)+R_6(X).
\]

### New results

- The projected signed excess satisfies
  \[
  \boxed{\limsup_{X\to\infty}E_6(X)\le 0.7068.}
  \]
  The argument uses [Pascadi’s distribution estimates](https://arxiv.org/pdf/2505.00653#page=20).
- All individual-prime interactions in the remainder cancel asymptotically.
- Certain interactions involving multiple primes also cancel beyond the square root, in restricted regions reaching exponents arbitrarily close to \(5/8\).

### The remaining obstacle

It would now suffice to establish
\[
\boxed{\liminf_{X\to\infty}R_6(X)\le 0.2585.}
\]

The numerical results are encouraging.

| \(X\) | Projected excess | Remainder |
|---:|---:|---:|
| \(10^6\) | 0.001075 | −0.036085 |
| \(10^7\) | −0.000039 | −0.045837 |
| \(10^8\) | 0.000341 | −0.039746 |
| \(10^9\) | 0.000005 | −0.038476 |

The remaining difficulty is proving cancellation between configurations where exactly one neighboring integer is composite and configurations where both are composite.

### Files and verification

- [Mathematical research notes](<C:/Users/timsa/My Drive/complexity.zone/complexityzone/src/primektuples/lean/INVERSE_PROJECTION.md>)
- [Lean proofs](<C:/Users/timsa/My Drive/complexity.zone/complexityzone/src/primektuples/lean/BitstringSieve/InverseProjection.lean>)
- [Certified numerical bounds](<C:/Users/timsa/My Drive/complexity.zone/complexityzone/src/primektuples/lean/checks/projection_bound.py>)

The full Lean build passed with **2,506 theorems and zero `sorry`**. Lean verifies the finite identities. The analytic estimates are mathematical arguments in the research notes.

The most promising next direction is equation (11) in those notes, exploiting the largest preceding prime to extend cancellation across the remaining large conductors.