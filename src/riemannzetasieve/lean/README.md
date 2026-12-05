# The Riemann zeta sieve: Lean 4 formalization

Lean 4 / Mathlib formalization of

> Tim Samshuijzen, *The Riemann zeta sieve* (June 2026, revised December 2026),
> `../RiemannZetaSieve.tex`

The formalization was made from the revision of 5 December 2026. It follows the paper
section by section, and the equation numbers below are those of the paper. It compiles with
Lean 4.37.0-rc2 and Mathlib commit `c2eaf80` of 5 December 2026 (`lakefile.toml` pins the
commit). It was first written for Lean 4.19.0 and Mathlib v4.19.0; the same day it was ported
to the Mathlib of the Lean playground (see "The web page" below).

## Result

| | |
| --- | --- |
| Theorems in the project | 71 |
| Proved completely (no `sorry`) | 71 |
| Open statements (hypotheses) | none |
| Axioms | Lean's three standard axioms only; no `native_decide` |

`ZetaSieve/Audit.lean` computes these numbers during the build. It stops the build if a
declaration contains or depends on a `sorry`, or if a fourth axiom appears.

Every statement of the paper is proved, with no extra assumption, except one classical fact
that the paper quotes: the Dirichlet series of `η(s)` converges (conditionally) for
`0 < Re(s) ≤ 1`. The formalization treats `η(s)` for `Re(s) > 1` only. It agrees with the
two corrections of the revision of 5 December 2026:

* The recurrence relation generates the primorial patterns for every `n`, not only for the
  worked examples `S_2`, `S_3` and `S_5`. This is the closed form `S_eq`, proved by induction
  on `n`.
* The sieve form of Dirichlet eta holds for `Re(s) > 1` only. For real `s` with
  `0 < s ≤ 1` the inner sum for `m = 0` diverges (`not_summable_eta_sieve_zero`).

## Conventions

* `prm n` is the paper's `p_n`, with `p_0 = 1`. So `prm 1 = 2`, `prm 2 = 3`, `prm 3 = 5`.
* `primorialN n` is the paper's `p_n#`, the product of the first `n` primes. So
  `primorialN 0 = 1`.
* `wheel n` is the set of the numbers `r` with `1 ≤ r ≤ p_n#` that are coprime with `p_n#`.
* `S n a m s` is the paper's `S_{p_n}(a, m, s)`, for every real `a`, natural `m` and complex
  `s`. The powers are Mathlib's complex powers.
* In the double sums the inner index is shifted. The paper's
  `∑_{n=1}^∞ 1/p_n^s · S_{p_{n-1}}(0, m, s)` is `∑' n, 1 / prm (n + 1) ^ s * S n 0 m s` in
  Lean. For η, the paper's sum from `n = 2` is `∑' n, 1 / prm (n + 2) ^ s * S (n + 1) 0 m s`.
* `∑'` (Mathlib's `tsum`) is `0` for a series that does not converge. So each formula with
  `∑'` also has a theorem with `HasSum`, which states that the series converge
  (`zeta_sieve_hasSum`, `odd_sieve_hasSum`, `hasSum_dirichletEta`).
* Mathlib has no Dirichlet eta. `dirichletEta s` is its Dirichlet series
  `∑' k, (-1)^k / (k + 1)^s`. Because `∑'` needs unconditional convergence, this is the eta
  function for `Re(s) > 1`, and every theorem about it assumes `Re(s) > 1`.

## Files

| File | Paper | Content |
| --- | --- | --- |
| `ZetaSieve/Basic.lean` | | `p_n`, `p_n#`, the wheel; prime factors of `p_n#`; decompositions `t = r + k · P` with `1 ≤ r ≤ P` |
| `ZetaSieve/Recurrence.lean` | eq. (2), "Calculating `S_{p_n}`" | the recurrence relation, its closed form, `S_2`, `S_3`, `S_5` |
| `ZetaSieve/Zeta.lean` | Theorem, eq. (1), Proof | the double sum is `ζ(s)` |
| `ZetaSieve/Eta.lean` | Dirichlet eta | the three forms of `η(s)`; divergence for real `0 < s ≤ 1` |
| `ZetaSieve/Congruence.lean` | Congruence relations and residue systems | `R_{p_n} = φ(p_n#) = ∏ (p_i - 1)`; congruence classes of the primes |
| `ZetaSieve/Audit.lean` | | checks: no `sorry`, only the standard axioms |

## What is proved

| Paper | Statement | Lean |
| --- | --- | --- |
| eq. (2) | The recurrence relation, literally. | `S` (definition) |
| Proof | The closed form: `S_{p_n}(a, m, s) = ∑ 1/(r + a + p_n# · m)^s` over the numbers `r` from `1` to `p_n#` coprime with `p_n#`, for every real `a`. | `S_eq` |
| Proof | The induction step: the sum over `k` gives the numbers from `1` to `p_{n+1}#` coprime with `p_n#`; the subtracted part is `p_{n+1}` times the wheel of `p_n#`, the multiples of `p_{n+1}` among them. | `coprimesUpTo_step_sum`, `wheel_succ_sum` |
| Calculating `S_{p_n}` | `S_2`, `S_3` and `S_5`, term by term. | `S_two`, `S_three`, `S_five` |
| Proof | The least prime factor of `p_{n+1} · (r + p_n# · m)` is `p_{n+1}`: the terms for `n` are the integers with least prime factor `p_{n+1}`. | `minFac_code` |
| Proof | Every integer `k ≥ 2` is `p_{n+1} · (r + p_n# · m)` for exactly one triple `(m, n, r)` with `r` in the wheel of `p_n#`. | `exists_code`, `code_injective` |
| Proof | The terms for fixed `m` and `n` add up to `1/p_{n+1}^s · S_{p_n}(0, m, s)`. | `sum_wheel_zetaTerm` |
| Theorem, eq. (1) | `ζ(s) = 1 + ∑_{m=0}^∞ ∑_{n=1}^∞ 1/p_n^s · S_{p_{n-1}}(0, m, s)` for `Re(s) > 1`. | `riemannZeta_eq_sieve` |
| Theorem, eq. (1) | The same, with the convergence of every inner sum and of the outer sum. | `zeta_sieve_hasSum` |
| Dirichlet eta, first line | `η(s) = 1 + ∑_{m=0}^∞ (-1/(2 + 2·m)^s + ∑_{n=2}^∞ 1/p_n^s · S_{p_{n-1}}(0, m, s))` for `Re(s) > 1`. | `dirichletEta_eq_sieve` |
| Dirichlet eta, second line | `η(s) = 1 - ∑_{m=1}^∞ 1/(2·m)^s + ∑_{m=0}^∞ ∑_{n=2}^∞ ...` | `dirichletEta_eq_sieve'` |
| Dirichlet eta, third line | `η(s) = 1 - 1/2^s · ζ(s) + ∑_{m=0}^∞ ∑_{n=2}^∞ ...` | `dirichletEta_eq_sieve''` |
| Dirichlet eta | `η(s) = ζ(s) - 2 · 1/2^s · ζ(s)`, with convergence. | `hasSum_dirichletEta` |
| Dirichlet eta | For real `s` with `0 < s ≤ 1` the inner sum for `m = 0` diverges: it contains `1/p^s` for every prime `p > 2`. | `not_summable_eta_sieve_zero` |
| Congruence relations | The number of terms in `S_{p_n}` is `R_{p_n} = φ(p_n#) = ∏_{i=1}^n (p_i - 1)`. | `card_wheel`, `totient_primorialN`, `card_wheel_eq_prod` |
| Congruence relations | Every prime greater than `p_n` satisfies exactly one congruence relation `p ≡ r (mod p_n#)` with `r` in the wheel. | `prime_modEq_wheel` |
| Congruence relations | The lists modulo `2`, `6` and `30`. | `prime_mod_two`, `prime_mod_six`, `prime_mod_thirty`; `wheel_one`, `wheel_two`, `wheel_three` |

The paragraph that compares the calculation with the sieve of Eratosthenes (Euler's sieve) is
a description, not a statement. Its content is proved: each composite number is removed
exactly once, by its least prime factor (`wheel_succ_sum`, `minFac_code`, `code_injective`).

## Build

The build output with Mathlib is about 6 GB, so build in a folder that is not synchronized
or deployed (not inside `src/`). Copy this folder there, then:

```
lake exe cache get
lake build
```

`lake build` prints no `declaration uses 'sorry'` warning and one line that starts with
`AUDIT:`. On this computer the toolchain is in WSL (Ubuntu): the build folder is
`~/riemannzetasieve-lean`, and `~/sync-build-riemannzetasieve.sh` copies the sources and
builds.

## The web page

The "lean" tab of `../index.html` shows these files with the goals before and after every
tactic, the type and documentation of every name (on hover), and Lean's messages. It reads them
from `../lean-info/<File>.json`. The page does not run Lean: `tools/ExtractInfo.lean` recorded
this information when Lean checked the files.

After you change a `.lean` file, make the JSON files again. In the build folder, after
`lake build`, run this command once for each file:

```
lake env lean --run tools/ExtractInfo.lean out/Basic.json ZetaSieve/Basic.lean
```

Then copy the files from `out/` to `../lean-info/`. Give one file per command: each run
imports Mathlib again, and Lean does not release that memory between files. One run with all
the files used more than the 7 GB that WSL has on this computer. On this computer,
`~/export-riemannzetasieve-info.sh` (in WSL) copies the sources, builds, exports every file
and copies the JSON files into `../lean-info/`.

The link "try it live" opens all the files in the Lean playground
([live.lean-lang.org](https://live.lean-lang.org), project "Latest Mathlib"), which checks them
on its server. The playground takes one file, so the export script also writes
`../lean-info/playground.lean`: the files in the order of the imports of `ZetaSieve.lean`,
without the `import ZetaSieve.…` lines. The script checks it with `lake env lean` (no error,
no warning, the `AUDIT:` line) before it copies it. The page puts the file into the link
(`#project=MathlibDemo&code=…`).

The playground rebuilds with the latest Mathlib (its build script runs `lake update`), so a
later change in Mathlib can break the link. Then set `rev` in `lakefile.toml` and the version
in `lean-toolchain` to the current Mathlib master (its `lean-toolchain`), run `lake update`
in the build folder and copy `lake-manifest.json` back here, fix the proofs, and run the
export again.

If you add or rename a file, change the list `FILES` in `../index.html`. If the number of
theorems, the axioms or the versions change, change the summary line (`#summary`), the
"Main results" table and the versions in the overview text in `../index.html`.
