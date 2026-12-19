# Brief: where to go next on prime pairs

Paths are relative to the Lean project folder `src/primektuples/lean`.

## What a review of all fronts found

Every line of attack on a fixed gap now ends in a signed sum at gap two
that must separate integers with an even number of prime factors from
those with an odd number. That is Selberg's parity problem. Your own
notes show that the current numerical targets cannot be reached with
the information the arguments use:

* `OVERLAPPING_PRODUCTS.md` §5: a measure that passes every test used
  by the Möbius-tail bounds has signed score above 0.92559. The target
  is 0.5705 and the bound is now 1.21851. More Buchstab subtractions
  cannot reach the target.
* `FIFTH_ROOT.md` §6, measure (10): every member count and every
  least-factor band is unchanged while the twin mass drops from 1 to 0.
  The same section shows that the earlier target 1.0535 contradicts (9)
  together with the Hardy–Littlewood upper prediction for twins.
* `PRIME_TRIPLE.md`: recording every prime factor in the band can miss a
  change of more than 0.804 in V.
* `ODD_PHASES.md` §7: a uniform operator-norm saving on the remaining
  matrix is impossible.
* `NEIGHBOR_CORRELATIONS.md` (comparison set) and `PATTERN_MASKS.md`
  (random binary words): all lower-order predictions can hold while the
  pattern is absent.

What is fully proved in Lean, with no hypotheses, is in the transfer:
Hardy–Littlewood for singletons, Hardy–Littlewood averaged over primorial
shifts, the equivalence with the paper's Hypothesis at c = (e^γ/2)^k,
and `pair_fifth` (at least 12% of the prediction survives at x^(1/5) for
every admissible pair).

## Priorities

### 1. Almost-prime pairs, fully in Lean

* **First step.** Prove in TupleTransfer: for every admissible pair
  H = {h₁, h₂} there are infinitely many n with n + h₁ and n + h₂ each a
  product of at most four primes (with multiplicity).
  * Use `pair_fifth` (`transfer/TupleTransfer/PairLower.lean`). Its
    hypothesis `LogDepth z (1/5)` is only a limit of log z / log x, so
    choose z(x) explicitly: the least integer with z⁵ > x + max H. Prove
    `LogDepth z (1/5)` for it.
  * Show that (x+1) · `rho H (z x)` tends to infinity.
  * `sifted H z x` counts n ≤ x with every n + h coprime to `primorial z`.
    The factor bound is the argument of `FifthRoot.four_factors`
    (`BitstringSieve/FifthRoot.lean`). TupleTransfer is a separate build,
    so restate that lemma there instead of importing BitstringSieve.
* **Next.** Lower the factor counts with a weighted sieve (Richert, Kuhn
  or Diamond–Halberstam–Richert weights). For each result, name the
  classical theorem it reproduces or improves.
* **Long term.** Chen's theorem: infinitely many primes p with p + 2 a
  product of at most two primes. It needs Bombieri–Vinogradov. First
  check what is already formalized: Mathlib, the PrimeNumberTheoremAnd
  project and any other Lean sieve formalizations, such as the Selberg
  sieve. Note any Lean or Mathlib version gap with this project
  (Lean 4.19).
* **Done means** sorry-free theorems, standard axioms only, the audit
  updated, and a line in "What is proved".

### 2. Averages over shifts and gaps

The parity problem does not block averaged statements. You already have
`averaged_hardyLittlewood` (primorial shifts), the positive fraction of
even gaps in `ODD_NEIGHBORS.md`, the dichotomy at each fixed even gap in
`ROUGH_CHANGES.md`, and the GRH mean-square estimate in
`NEIGHBOR_CORRELATIONS.md`.

* First, check the literature and say where each of these sits relative
  to known results, starting with Matomäki–Radziwiłł–Tao ("Correlations
  of the von Mangoldt and higher divisor functions I. Long shift ranges":
  Hardy–Littlewood for almost all shifts h ≤ H, H ≥ X^(8/33+ε)) and
  earlier work on averages over shifts. Confirm the exact statements
  yourself.
* Then choose an averaged statement that is either new or a clear
  formalization target. Prove it with every assumption stated as a named
  `Prop`, as the paper's Hypothesis is (for example GRH).

### 3. One named hypothesis for the fixed gap

* Choose **one** remaining signed estimate as the project's open
  hypothesis. Candidates:
  * `ODD_PHASES.md` (18): liminf R_{0.465} ≥ −0.00013;
  * the Möbius sum with signs μ(d)μ(e) on ce − ad = 2
    (`PROPER_PRODUCTS.md`, `CENTRAL_DIVISORS.md`, `SPLIT_DIVISORS.md`)
    beyond the ranges done so far (X^0.532, and 0.59 or 0.655 in
    `SPLIT_DIVISORS.md`).

  Prefer the cleanest statement, with the fewest inputs that are only
  on paper, closest to a named conjecture.
* State it in Lean as a definition. Prove that it implies
  `InfinitelyManyPrimeTuples {0, 2}`, as `OvertoneLedger.supply` and
  `EvenPairs.twin_iff` do.
* Write a note that relates it to known conjectures:
  * two-point Chowla at shift two (Tao proved the logarithmically
    averaged version);
  * Elliott–Halberstam and its generalization;
  * bilinear (Type II) estimates at a fixed shift.

  Say which implications hold. If it is at least as hard as one of them,
  say so plainly.
* For calibration: Polymath 8b ("Variants of the Selberg sieve, and
  bounded intervals containing many primes") gets gaps of at most 6
  under the generalized Elliott–Halberstam conjecture and explains why
  parity stops sieve methods there. Heath-Brown (1983) showed that
  infinitely many Siegel zeros would give infinitely many twin primes.
  The exceptional-zero result in `SAME_PARITY.md` should cite that.
  Confirm the exact statements.
* After that, do not add to this line until there is a genuinely
  parity-sensitive input. `OVERLAPPING_PRODUCTS.md` §5 names one: a
  statistic that sees the parity of the number of unmarked prime factors
  at the actual shift of two.

## Pause

* More Buchstab subtractions or band refinements on the Möbius tail.
* New sufficient tests in the correlation-flow chain that use only
  member counts or least-factor bands.
* The descent fronts (`MIXED.md` through `ORBIT_NORMS.md`) and the
  signed-composite fronts. Do not reopen them unless the input from
  priority 3 appears.
* Finite counts at 10⁹ (eligible pairs, odd proportions) as evidence of
  progress. They do not bear on unbounded cutoffs; keep them as checks.

## Rules for every new note

1. **Parity check before the work.** List the information the argument
   will use. Build the extremal model for exactly that information, as in
   `FIFTH_ROOT.md` §6 and `OVERLAPPING_PRODUCTS.md` §5. Compare its
   score with the target. If the model beats the target, do not start;
   record the result in a short "Parity check" section.
2. **Input ledger.** Label each analytic input as one of: proved in Lean;
   a published theorem, with paper and theorem number; argued in this
   note; or proposed and unproved. The README summary must say when a
   result depends on the last two. This applies now to:
   * the "proposed extension of a recent bilinear estimate" in
     `BALANCED_TRANSFER.md`;
   * the November 2026 preprint by Pascadi used in
     `CENTRAL_DIVISORS.md`. Give its arXiv id and the exact statements
     used.
3. **Numerical sanity checks for precise constants.** Compute the
   bounded quantity at finite X where possible, so a sign or factor slip
   shows up. An example is 0.000000054 + o(1) in `LONG_COFACTOR.md`.
4. **Literature first.** Before a new front, check whether the statement,
   or a stronger one, is already known, and cite it.
5. **Keep the conventions.** No `sorry`, only the standard axioms, the
   audit, and the "remains open" markers in the README.

## Expectation

No route in the project currently looks likely to prove the twin prime
conjecture. The realistic gains are:

* Lean-checked almost-prime and averaged theorems;
* one precisely stated hypothesis for the fixed gap, placed honestly
  among the known conjectures.
