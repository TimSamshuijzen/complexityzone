# Source and porting notes

This directory contains a source port of part of
[cslib-frontier](https://github.com/cslib-community/cslib-frontier/tree/f94cbdcf742ad773666384ac98f30f0ee19763e7),
at commit `f94cbdcf742ad773666384ac98f30f0ee19763e7`. The original files
use Lean 4.37.0. The copies here build with the Chen package's pinned
Lean 4.32.2 and Mathlib. The original [LICENSE](LICENSE) and [NOTICE](NOTICE)
are included. The notice also covers other portions of upstream.

* Abdulrahman Diaa wrote the four
  [VaughanIdentity modules](https://github.com/cslib-community/cslib-frontier/tree/f94cbdcf742ad773666384ac98f30f0ee19763e7/CslibFrontier/Foundations/NumberTheory/VaughanIdentity).
  The theorem used here is
  [`norm_sum_vonMangoldt_fourierChar_le`](https://github.com/cslib-community/cslib-frontier/blob/f94cbdcf742ad773666384ac98f30f0ee19763e7/CslibFrontier/Foundations/NumberTheory/VaughanIdentity/ExponentialSums.lean).
* The harmonic-number lemmas at the start of [ExponentialSums.lean](ExponentialSums.lean)
  come from Renfei Zhou's [Harmonic.lean](https://github.com/cslib-community/cslib-frontier/blob/f94cbdcf742ad773666384ac98f30f0ee19763e7/CslibFrontier/Foundations/NumberTheory/Harmonic.lean).

The port replaces the module headers and imports, omits unrelated
Heath-Brown and Möbius results, uses the earlier arithmetic-function
and ZMod APIs and replaces upstream cast tactics with explicit casts
and arithmetic proofs. The harmonic lemmas are in the Vaughan namespace.
The trigonometric lower bound `two_mul_norm_unitAddCircle_le_abs_sin`
is public so the periodic model can use the same estimate.
The exponential-sum theorem retains the upstream constant 80.
All proofs are compiled locally from source and included in the axiom audit.
