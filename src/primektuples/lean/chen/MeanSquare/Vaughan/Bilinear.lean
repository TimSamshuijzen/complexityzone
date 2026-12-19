/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

-- Adapted for Lean 4.32.2. See SOURCES.md for sources and changes.
import Mathlib.Analysis.Complex.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MeanSquare.Vaughan.DivisorMoments


namespace Cslib.NumberTheory.VaughanIdentity

open scoped ArithmeticFunction ArithmeticFunction.zeta ArithmeticFunction.Moebius BigOperators
open ArithmeticFunction Finset

/-! ### Vaughan sum decompositions over `Ioc 0 N` -/

private theorem sum_Ioc_truncLe_smul {R M : Type*} [Semiring R] [AddCommGroup M] [Module R M]
    (N U : ℕ) (f : ArithmeticFunction R) (φ : ℕ → M) :
    ∑ n ∈ Ioc 0 N, truncLe U f n • φ n = ∑ n ∈ Ioc 0 (min N U), f n • φ n := by
  have hsub : Ioc 0 (min N U) ⊆ Ioc 0 N := Finset.Ioc_subset_Ioc_right (min_le_left _ _)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun n hn => ?_
    have hnU : n ≤ U := (Finset.mem_Ioc.mp hn).2.trans (min_le_right _ _)
    simp [truncLe_apply, hnU]
  · intro n hn hnot
    rw [Finset.mem_Ioc] at hn hnot
    rw [truncLe_eq_zero_of_lt _ (by omega : U < n), zero_smul]

private theorem sum_Ioc_typeI_smul {R M : Type*} [Semiring R] [AddCommGroup M] [Module R M]
    (N B : ℕ) (f g : ArithmeticFunction R) (hf : ∀ m, B < m → f m = 0) (φ : ℕ → M) :
    ∑ n ∈ Ioc 0 N, (f * g) n • φ n =
      ∑ m ∈ Ioc 0 (min N B), f m • ∑ k ∈ Ioc 0 (N / m), g k • φ (m * k) := by
  rw [sum_Ioc_mul_smul_eq]
  have hsub : Ioc 0 (min N B) ⊆ Ioc 0 N := Finset.Ioc_subset_Ioc_right (min_le_left _ _)
  rw [← Finset.sum_subset hsub]
  intro m hm hnot
  rw [Finset.mem_Ioc] at hm hnot
  rw [hf m (by omega), zero_smul]

private theorem sum_Ioc_typeI_zeta_smul {R M : Type*} [Semiring R] [AddCommGroup M] [Module R M]
    (N B : ℕ) (f : ArithmeticFunction R) (hf : ∀ m, B < m → f m = 0) (φ : ℕ → M) :
    ∑ n ∈ Ioc 0 N, (f * (ζ : ArithmeticFunction R)) n • φ n =
      ∑ m ∈ Ioc 0 (min N B), f m • ∑ k ∈ Ioc 0 (N / m), φ (m * k) := by
  rw [sum_Ioc_typeI_smul N B f _ hf φ]
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [natCoe_apply, zeta_apply_ne (Finset.mem_Ioc.mp hk).1.ne', Nat.cast_one, one_smul]

private theorem sum_Ioc_typeII_smul {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (N U V : ℕ) (f : ArithmeticFunction R) (φ : ℕ → M) :
    ∑ n ∈ Ioc 0 N, (truncGt U f * vaughanTypeIICoeff (R := R) V) n • φ n =
      ∑ m ∈ Ioc U (N / (V + 1)), f m •
        ∑ k ∈ Ioc V (N / m), vaughanTypeIICoeff (R := R) V k • φ (m * k) := by
  rw [sum_Ioc_mul_smul_eq]
  have hNV : N / (V + 1) ≤ N := Nat.div_le_self N (V + 1)
  have hsub_m : Ioc U (N / (V + 1)) ⊆ Ioc 0 N :=
    Finset.Ioc_subset_Ioc (Nat.zero_le U) hNV
  rw [← Finset.sum_subset hsub_m]
  · refine Finset.sum_congr rfl fun m hm => ?_
    have hm_gt : U < m := (Finset.mem_Ioc.mp hm).1
    simp only [truncGt_apply, hm_gt, ↓reduceIte]
    congr 1
    have hsub_k : Ioc V (N / m) ⊆ Ioc 0 (N / m) := Finset.Ioc_subset_Ioc (Nat.zero_le V) le_rfl
    refine (Finset.sum_subset hsub_k fun k hk hnot => ?_).symm
    rw [Finset.mem_Ioc] at hk hnot
    rw [vaughanTypeIICoeff_eq_zero_of_le (by omega), zero_smul]
  · intro m hm hnot
    rw [Finset.mem_Ioc] at hm hnot
    by_cases hmU : m ≤ U
    · rw [truncGt_eq_zero_of_le _ hmU, zero_smul]
    · have hm_big : N / (V + 1) < m := by omega
      have hNm_le : N / m ≤ V := by
        have hlt : N < m * (V + 1) := (Nat.div_lt_iff_lt_mul (Nat.succ_pos V)).mp hm_big
        have hlt2 : N / m < V + 1 := (Nat.div_lt_iff_lt_mul hm.1).mpr (by rwa [mul_comm])
        omega
      have hzero : ∑ k ∈ Ioc 0 (N / m), vaughanTypeIICoeff (R := R) V k • φ (m * k) = 0 :=
        Finset.sum_eq_zero fun k hk => by
          rw [vaughanTypeIICoeff_eq_zero_of_le ((Finset.mem_Ioc.mp hk).2.trans hNm_le), zero_smul]
      rw [hzero, smul_zero]

/-- Foundational step toward `#17963`: Vaughan's identity for sums of `Λ`, decomposing
`∑ n ∈ Ioc 0 N, Λ n • φ n` into a short head (`n ≤ U`), linear Type I sums (`m ≤ U * V`),
log-weighted Type I sums (`d ≤ V`), and bilinear Type II sums (`U < m ≤ N / (V + 1)`,
`V < k ≤ N / m`) (after [Vaughan1977]; [IwaniecKowalski2004]). -/
theorem sum_Ioc_vonMangoldt_smul_eq_vaughan {M : Type*} [AddCommGroup M] [Module ℝ M]
    (N U V : ℕ) (φ : ℕ → M) :
    ∑ n ∈ Ioc 0 N, Λ n • φ n =
      ∑ n ∈ Ioc 0 (min N U), Λ n • φ n +
        ∑ m ∈ Ioc 0 (min N (U * V)), vaughanVonMangoldtTypeICoeff U V m •
          ∑ k ∈ Ioc 0 (N / m), φ (m * k) +
        ∑ d ∈ Ioc 0 (min N V), (μ d : ℝ) •
          ∑ k ∈ Ioc 0 (N / d), Real.log k • φ (d * k) +
        ∑ m ∈ Ioc U (N / (V + 1)), Λ m •
          ∑ k ∈ Ioc V (N / m), vaughanTypeIICoeff (R := ℝ) V k • φ (m * k) := by
  have hpoint : ∀ n ∈ Ioc 0 N, Λ n • φ n =
      truncLe U Λ n • φ n +
        (vaughanVonMangoldtTypeICoeff U V * (ζ : ArithmeticFunction ℝ)) n • φ n +
        (truncLe V (μ : ArithmeticFunction ℝ) * ArithmeticFunction.log) n • φ n +
        (truncGt U Λ * vaughanTypeIICoeff (R := ℝ) V) n • φ n := fun n _ => by
    rw [vaughan_vonMangoldt_apply U V n, add_smul, add_smul, add_smul]
  rw [Finset.sum_congr rfl hpoint, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib]
  have h1 := sum_Ioc_typeI_zeta_smul N (U * V) (vaughanVonMangoldtTypeICoeff U V)
    (fun _ hm => vaughanVonMangoldtTypeICoeff_eq_zero_of_lt hm) φ
  have h2 : ∑ n ∈ Ioc 0 N, (truncLe V (μ : ArithmeticFunction ℝ) * ArithmeticFunction.log) n •
      φ n = ∑ d ∈ Ioc 0 (min N V), (μ d : ℝ) •
        ∑ k ∈ Ioc 0 (N / d), Real.log k • φ (d * k) := by
    rw [sum_Ioc_typeI_smul N V _ _ (fun _ => truncLe_eq_zero_of_lt _) φ]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdV : d ≤ V := (Finset.mem_Ioc.mp hd).2.trans (min_le_right _ _)
    simp only [truncLe_apply, hdV, ↓reduceIte, intCoe_apply]
    rfl
  rw [sum_Ioc_truncLe_smul, h1, h2, sum_Ioc_typeII_smul]

/-! ### Discrete Abel summation for logarithmic Type I weights -/

/-- Discrete summation by parts for `∑ k ∈ Ioc 0 N, Real.log k • g k`. -/
theorem sum_Ioc_log_smul_eq_sub {M : Type*} [AddCommGroup M] [Module ℝ M]
    (N : ℕ) (g : ℕ → M) :
    ∑ k ∈ Ioc 0 N, Real.log k • g k =
      Real.log N • (∑ j ∈ Ioc 0 N, g j) -
        ∑ k ∈ Ioc 0 (N - 1), (Real.log (k + 1) - Real.log k) • (∑ j ∈ Ioc 0 k, g j) := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · have hpos : 0 < N := Nat.pos_of_ne_zero hN
    let g' : ℕ → M := fun i => if i = 0 then 0 else g i
    have hL : ∑ k ∈ Ioc 0 N, Real.log k • g k = ∑ k ∈ Ioc 0 N, Real.log k • g' k :=
      Finset.sum_congr rfl fun k hk => by simp [g', (Finset.mem_Ioc.mp hk).1.ne']
    have hG : ∀ k : ℕ, ∑ i ∈ range (k + 1), g' i = ∑ j ∈ Ioc 0 k, g j := fun k => by
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos k)]
      simp only [g', ite_true, zero_add]
      rw [show (1 : ℕ) = Order.succ 0 from rfl, show k.succ = Order.succ k from rfl,
        Finset.Ico_succ_succ_eq_Ioc]
      refine Finset.sum_congr rfl fun j hj => by simp [(Finset.mem_Ioc.mp hj).1.ne']
    rw [hL, Finset.sum_Ioc_by_parts (fun k => Real.log k) g' hpos]
    simp only [zero_add, Nat.cast_one, Real.log_one, zero_smul, sub_zero, hG, Nat.cast_add]

/-- Reduces a logarithmically weighted sum `∑ k ∈ Ioc 0 N, Real.log k • g k` to unweighted
partial-sum bounds `‖∑ j ∈ Ioc 0 t, g j‖ ≤ B`. -/
theorem norm_sum_Ioc_log_smul_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (N : ℕ) (g : ℕ → E) {B : ℝ} (hB : ∀ t ∈ Ioc 0 N, ‖∑ j ∈ Ioc 0 t, g j‖ ≤ B) :
    ‖∑ k ∈ Ioc 0 N, Real.log k • g k‖ ≤ 2 * Real.log N * B := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN
    have hlog_nonneg : 0 ≤ Real.log N := Real.log_natCast_nonneg N
    rw [sum_Ioc_log_smul_eq_sub]
    have h1 : ‖Real.log N • (∑ j ∈ Ioc 0 N, g j)‖ ≤ Real.log N * B := by
      rw [norm_smul, Real.norm_of_nonneg hlog_nonneg]
      exact mul_le_mul_of_nonneg_left (hB N (Finset.mem_Ioc.mpr ⟨hN1, le_rfl⟩)) hlog_nonneg
    have htel : ∑ k ∈ Ioc 0 (N - 1),
        (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) = Real.log N := by
      rw [← Finset.Ico_succ_succ_eq_Ioc, Order.succ_eq_add_one, Order.succ_eq_add_one,
        zero_add, Nat.sub_add_cancel hN1,
        Finset.sum_Ico_sub (fun k : ℕ => Real.log (k : ℝ)) hN1]
      simp
    have h2 : ‖∑ k ∈ Ioc 0 (N - 1),
          (Real.log (k + 1) - Real.log k) • (∑ j ∈ Ioc 0 k, g j)‖ ≤ Real.log N * B := by
      calc ‖∑ k ∈ Ioc 0 (N - 1),
            (Real.log (k + 1) - Real.log k) • (∑ j ∈ Ioc 0 k, g j)‖
          ≤ ∑ k ∈ Ioc 0 (N - 1),
              ‖(Real.log (k + 1) - Real.log k) • (∑ j ∈ Ioc 0 k, g j)‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ Ioc 0 (N - 1), (Real.log (k + 1) - Real.log k) * B := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hk_pos : 0 < k := (Finset.mem_Ioc.mp hk).1
            have hdiff : 0 ≤ Real.log (k + 1) - Real.log k :=
              sub_nonneg.mpr (Real.log_le_log (Nat.cast_pos.mpr hk_pos) (by norm_cast; omega))
            rw [norm_smul, Real.norm_of_nonneg hdiff]
            exact mul_le_mul_of_nonneg_left
              (hB k (Finset.mem_Ioc.mpr ⟨hk_pos, by have := (Finset.mem_Ioc.mp hk).2; omega⟩))
              hdiff
        _ = (∑ k ∈ Ioc 0 (N - 1), (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ))) * B := by
            rw [← Finset.sum_mul]
            congr 1
            refine Finset.sum_congr rfl fun k _ => by push_cast; rfl
        _ = Real.log N * B := by rw [htel]
    calc ‖Real.log N • (∑ j ∈ Ioc 0 N, g j) -
          ∑ k ∈ Ioc 0 (N - 1), (Real.log (k + 1) - Real.log k) • (∑ j ∈ Ioc 0 k, g j)‖
        ≤ ‖Real.log N • (∑ j ∈ Ioc 0 N, g j)‖ +
            ‖∑ k ∈ Ioc 0 (N - 1),
              (Real.log (k + 1) - Real.log k) • (∑ j ∈ Ioc 0 k, g j)‖ := norm_sub_le _ _
      _ ≤ Real.log N * B + Real.log N * B := add_le_add h1 h2
      _ = 2 * Real.log N * B := by ring

/-! ### Dyadic interval partitioning -/

/-- The `j`-th dyadic block intersecting `Ioc U M`, covering `Ioc U M ∩ [2 ^ j, 2 ^ (j + 1))`. -/
def dyadicBlock (U M j : ℕ) : Finset ℕ :=
  Ioc (max U (2 ^ j - 1)) (min M (2 ^ (j + 1) - 1))

theorem dyadicBlock_def (U M j : ℕ) :
    dyadicBlock U M j = Ioc (max U (2 ^ j - 1)) (min M (2 ^ (j + 1) - 1)) := by
  rfl

theorem mem_dyadicBlock_iff {U M j m : ℕ} :
    m ∈ dyadicBlock U M j ↔ m ∈ Ioc U M ∧ 2 ^ j ≤ m ∧ m < 2 ^ (j + 1) := by
  rw [dyadicBlock_def, Finset.mem_Ioc, Finset.mem_Ioc]
  set P := 2 ^ j
  have hpow : 1 ≤ P := Nat.one_le_two_pow
  have hpow1 : 2 ^ (j + 1) = 2 * P := by rw [pow_succ, mul_comm]
  rw [hpow1]
  omega

theorem dyadicBlock_pairwiseDisjoint (U M : ℕ) :
    (Set.univ : Set ℕ).PairwiseDisjoint (dyadicBlock U M) := by
  intro j₁ _ j₂ _ hne
  refine Finset.disjoint_left.mpr fun m hm₁ hm₂ => ?_
  rw [mem_dyadicBlock_iff] at hm₁ hm₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hpow : 2 ^ (j₁ + 1) ≤ 2 ^ j₂ := Nat.pow_le_pow_right (by decide) hlt
    omega
  · have hpow : 2 ^ (j₂ + 1) ≤ 2 ^ j₁ := Nat.pow_le_pow_right (by decide) hgt
    omega

/-- The dyadic blocks `dyadicBlock U M j` for `j ∈ Icc (Nat.log 2 (U + 1)) (Nat.log 2 M)`
partition `Ioc U M`. -/
theorem biUnion_dyadicBlock_eq_Ioc (U M : ℕ) :
    (Icc (Nat.log 2 (U + 1)) (Nat.log 2 M)).biUnion (dyadicBlock U M) = Ioc U M := by
  ext m
  rw [Finset.mem_biUnion, Finset.mem_Ioc]
  constructor
  · rintro ⟨j, _, hm⟩
    exact Finset.mem_Ioc.mp (mem_dyadicBlock_iff.mp hm).1
  · intro hm
    have hm_pos : 0 < m := lt_of_le_of_lt (Nat.zero_le U) hm.1
    refine ⟨Nat.log 2 m, Finset.mem_Icc.mpr ⟨Nat.log_mono_right hm.1, Nat.log_mono_right hm.2⟩, ?_⟩
    exact mem_dyadicBlock_iff.mpr
      ⟨Finset.mem_Ioc.mpr hm, Nat.pow_log_le_self 2 hm_pos.ne',
        Nat.lt_pow_succ_log_self (by decide) m⟩

theorem dyadicBlock_right_le_double (U M j : ℕ) :
    min M (2 ^ (j + 1) - 1) ≤ 2 * (max U (2 ^ j - 1) + 1) := by
  set P := 2 ^ j
  have hP : 1 ≤ P := Nat.one_le_two_pow
  have hpow1 : 2 ^ (j + 1) = 2 * P := by rw [pow_succ, mul_comm]
  rw [hpow1]
  have h1 : P ≤ max U (P - 1) + 1 := by omega
  have h2 : min M (2 * P - 1) ≤ 2 * P := by omega
  exact h2.trans (Nat.mul_le_mul_left 2 h1)

/-- Splits a sum over `Ioc U M` into dyadic block sums over
`j ∈ Icc (Nat.log 2 (U + 1)) (Nat.log 2 M)`. -/
theorem sum_Ioc_eq_sum_dyadic {M' : Type*} [AddCommMonoid M'] (U M : ℕ) (F : ℕ → M') :
    ∑ m ∈ Ioc U M, F m =
      ∑ j ∈ Icc (Nat.log 2 (U + 1)) (Nat.log 2 M), ∑ m ∈ dyadicBlock U M j, F m := by
  rw [← biUnion_dyadicBlock_eq_Ioc U M,
    Finset.sum_biUnion (fun i _ j _ hij => dyadicBlock_pairwiseDisjoint U M (Set.mem_univ i)
      (Set.mem_univ j) hij)]

/-! ### Cauchy–Schwarz dispersion inequality for Type II bilinear sums -/

private theorem sum_Ioc_sq_norm_eq_inner (L R V N : ℕ) (β f : ℕ → ℂ) :
    ∑ m ∈ Ioc L R, ‖∑ k ∈ Ioc V (N / m), β k * f (m * k)‖ ^ 2 =
      ∑ k₁ ∈ Ioc V (N / (L + 1)), ∑ k₂ ∈ Ioc V (N / (L + 1)),
        ((β k₁ * star (β k₂)) *
          ∑ m ∈ Ioc L (min R (min (N / k₁) (N / k₂))), f (m * k₁) * star (f (m * k₂))).re := by
  set K := N / (L + 1)
  have hnorm_re : ∀ m ∈ Ioc L R, ‖∑ k ∈ Ioc V (N / m), β k * f (m * k)‖ ^ 2 =
      ∑ k₁ ∈ Ioc V K, ∑ k₂ ∈ Ioc V K, (if m ≤ N / k₁ ∧ m ≤ N / k₂ then
          ((β k₁ * star (β k₂)) * (f (m * k₁) * star (f (m * k₂)))).re else 0) := by
    intro m hm
    have hsum_eq : ∑ k ∈ Ioc V (N / m), β k * f (m * k) =
        ∑ k ∈ Ioc V K, (if m ≤ N / k then β k * f (m * k) else 0) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr (Finset.ext fun k => ?_) fun _ _ => rfl
      have hmp := lt_of_le_of_lt (Nat.zero_le L) (Finset.mem_Ioc.mp hm).1
      simp only [Finset.mem_filter, Finset.mem_Ioc]
      refine ⟨fun ⟨hk1, hk2⟩ => ⟨⟨hk1, hk2.trans (Nat.div_le_div_left (Finset.mem_Ioc.mp hm).1
        (Nat.succ_pos L))⟩, (Nat.le_div_iff_mul_le (lt_of_le_of_lt (Nat.zero_le V) hk1)).mpr
        (mul_comm m k ▸ (Nat.le_div_iff_mul_le hmp).mp hk2)⟩, fun ⟨⟨hk1, _⟩, hmk⟩ => ⟨hk1,
        (Nat.le_div_iff_mul_le hmp).mpr (mul_comm k m ▸ (Nat.le_div_iff_mul_le
        (lt_of_le_of_lt (Nat.zero_le V) hk1)).mp hmk)⟩⟩
    rw [← Complex.normSq_eq_norm_sq, ← Complex.ofReal_re (Complex.normSq _), ← Complex.mul_conj,
      ← Complex.star_def, hsum_eq, Finset.sum_mul, star_sum]
    simp_rw [Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => ?_
    by_cases h1 : m ≤ N / k₁
    · by_cases h2 : m ≤ N / k₂
      · simp only [h1, h2, true_and, ite_true, star_mul]
        exact congrArg Complex.re (by ring)
      · simp [h1, h2]
    · simp [h1]
  rw [Finset.sum_congr rfl hnorm_re, Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := Ioc L R) (t := Ioc V K), Finset.mul_sum, Complex.re_sum,
    ← Finset.sum_filter]
  refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ =>
    Finset.sum_congr (Finset.ext fun m => by
      simp only [Finset.mem_filter, Finset.mem_Ioc, le_min_iff]; omega) fun _ _ => rfl

/-- Cauchy–Schwarz dispersion inequality for Type II bilinear sums over `Ioc L R` and
`Ioc V (N / m)` (after [Davenport2000]; [IwaniecKowalski2004]; [Vaughan1997]). -/
theorem norm_bilinear_typeII_sq_le (L R V N : ℕ) (α β f : ℕ → ℂ) :
    ‖∑ m ∈ Ioc L R, α m * ∑ k ∈ Ioc V (N / m), β k * f (m * k)‖ ^ 2 ≤
      (∑ m ∈ Ioc L R, ‖α m‖ ^ 2) *
        ∑ k₁ ∈ Ioc V (N / (L + 1)), ‖β k₁‖ ^ 2 *
          ∑ k₂ ∈ Ioc V (N / (L + 1)),
            ‖∑ m ∈ Ioc L (min R (min (N / k₁) (N / k₂))), f (m * k₁) * star (f (m * k₂))‖ := by
  set K := N / (L + 1)
  refine ((pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans_eq
    (Finset.sum_congr rfl fun _ _ => norm_mul _ _)) 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)).trans
    (mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  rw [sum_Ioc_sq_norm_eq_inner]
  let I : ℕ → ℕ → ℝ := fun k₁ k₂ =>
    ‖∑ m ∈ Ioc L (min R (min (N / k₁) (N / k₂))), f (m * k₁) * star (f (m * k₂))‖
  have hsym : ∀ k₁ k₂, I k₁ k₂ = I k₂ k₁ := fun k₁ k₂ => by
    dsimp only [I]
    rw [min_comm (N / k₁) (N / k₂), ← norm_star, star_sum]
    exact congrArg norm (Finset.sum_congr rfl fun _ _ => by rw [star_mul, star_star, mul_comm])
  calc _ ≤ ∑ k₁ ∈ Ioc V K, ∑ k₂ ∈ Ioc V K,
          ((1 / 2 : ℝ) * (‖β k₁‖ ^ 2 * I k₁ k₂ + ‖β k₂‖ ^ 2 * I k₁ k₂)) :=
        Finset.sum_le_sum fun k₁ _ => Finset.sum_le_sum fun k₂ _ =>
          (Complex.re_le_norm _).trans <| by
            rw [norm_mul, norm_mul, norm_star]
            exact (mul_le_mul_of_nonneg_right (by linarith [two_mul_le_add_sq ‖β k₁‖ ‖β k₂‖] :
              ‖β k₁‖ * ‖β k₂‖ ≤ (1 / 2 : ℝ) * (‖β k₁‖ ^ 2 + ‖β k₂‖ ^ 2))
              (norm_nonneg _)).trans_eq (by rw [mul_assoc, add_mul])
    _ = ∑ k₁ ∈ Ioc V K, ‖β k₁‖ ^ 2 * ∑ k₂ ∈ Ioc V K, I k₁ k₂ := by
        simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
        rw [Finset.sum_comm (f := fun k₁ k₂ => ‖β k₂‖ ^ 2 * I k₁ k₂),
          show (∑ x ∈ Ioc V K, ∑ y ∈ Ioc V K, ‖β x‖ ^ 2 * I y x) =
            ∑ x ∈ Ioc V K, ∑ y ∈ Ioc V K, ‖β x‖ ^ 2 * I x y from
            Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [hsym y x],
          ← two_mul, ← mul_assoc, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_mul]
        simp_rw [Finset.mul_sum]

/-- Uniform inner-sum specialization of `norm_bilinear_typeII_sq_le`. -/
theorem norm_bilinear_typeII_le_of_inner (L R V N : ℕ) (α β f : ℕ → ℂ) {D : ℝ}
    (hinner : ∀ k₁ ∈ Ioc V (N / (L + 1)), ∑ k₂ ∈ Ioc V (N / (L + 1)),
      ‖∑ m ∈ Ioc L (min R (min (N / k₁) (N / k₂))), f (m * k₁) * star (f (m * k₂))‖ ≤ D) :
    ‖∑ m ∈ Ioc L R, α m * ∑ k ∈ Ioc V (N / m), β k * f (m * k)‖ ≤
      Real.sqrt ((∑ m ∈ Ioc L R, ‖α m‖ ^ 2) * (∑ k ∈ Ioc V (N / (L + 1)), ‖β k‖ ^ 2) * D) := by
  refine Real.le_sqrt_of_sq_le ?_
  refine (norm_bilinear_typeII_sq_le L R V N α β f).trans ?_
  have h1 : ∑ k₁ ∈ Ioc V (N / (L + 1)), ‖β k₁‖ ^ 2 * ∑ k₂ ∈ Ioc V (N / (L + 1)),
        ‖∑ m ∈ Ioc L (min R (min (N / k₁) (N / k₂))), f (m * k₁) * star (f (m * k₂))‖ ≤
      (∑ k₁ ∈ Ioc V (N / (L + 1)), ‖β k₁‖ ^ 2) * D := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun k₁ hk₁ => mul_le_mul_of_nonneg_left (hinner k₁ hk₁) (sq_nonneg _)
  calc (∑ m ∈ Ioc L R, ‖α m‖ ^ 2) * _
      ≤ (∑ m ∈ Ioc L R, ‖α m‖ ^ 2) *
          ((∑ k₁ ∈ Ioc V (N / (L + 1)), ‖β k₁‖ ^ 2) * D) :=
        mul_le_mul_of_nonneg_left h1 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    _ = (∑ m ∈ Ioc L R, ‖α m‖ ^ 2) * (∑ k ∈ Ioc V (N / (L + 1)), ‖β k‖ ^ 2) * D := by ring

/-! ### General Vaughan Type I / Type II reduction theorem -/

/-- Bounds the short initial head `∑ n ∈ Ioc 0 (min N U), Λ n • f n` when
`‖f n‖ ≤ 1` for `n ∈ Ioc 0 (min N U)`. -/
theorem norm_vaughan_head_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (N U : ℕ) {f : ℕ → E} (hf : ∀ n ∈ Ioc 0 (min N U), ‖f n‖ ≤ 1) :
    ‖∑ n ∈ Ioc 0 (min N U), Λ n • f n‖ ≤ (Real.log 4 + 4) * U := by
  calc ‖∑ n ∈ Ioc 0 (min N U), Λ n • f n‖
      ≤ ∑ n ∈ Ioc 0 (min N U), ‖Λ n • f n‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Ioc 0 (min N U), Λ n := by
        refine Finset.sum_le_sum fun n hn => ?_
        rw [norm_smul, Real.norm_of_nonneg vonMangoldt_nonneg]
        exact mul_le_of_le_one_right vonMangoldt_nonneg (hf n hn)
    _ ≤ (Real.log 4 + 4) * (min N U : ℕ) := by
        have hpsi : ∑ n ∈ Ioc 0 (min N U), Λ n = Chebyshev.psi (min N U : ℕ) := by
          rw [Chebyshev.psi, Nat.floor_natCast]
        rw [hpsi]
        exact Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg _)
    _ ≤ (Real.log 4 + 4) * U := by
        gcongr
        exact min_le_right N U

private theorem norm_vaughan_typeI_lin_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (N U V : ℕ) (f : ℕ → E) {B₁ : ℕ → ℝ}
    (hB₁ : ∀ m ∈ Ioc 0 (min N (U * V)), ‖∑ k ∈ Ioc 0 (N / m), f (m * k)‖ ≤ B₁ m) :
    ‖∑ m ∈ Ioc 0 (min N (U * V)),
        vaughanVonMangoldtTypeICoeff U V m • ∑ k ∈ Ioc 0 (N / m), f (m * k)‖ ≤
      Real.log N * ∑ m ∈ Ioc 0 (min N (U * V)), B₁ m := by
  have hlog_nonneg : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  calc ‖∑ m ∈ Ioc 0 (min N (U * V)), vaughanVonMangoldtTypeICoeff U V m •
        ∑ k ∈ Ioc 0 (N / m), f (m * k)‖
      ≤ ∑ m ∈ Ioc 0 (min N (U * V)),
          |vaughanVonMangoldtTypeICoeff U V m| * ‖∑ k ∈ Ioc 0 (N / m), f (m * k)‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
        rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ m ∈ Ioc 0 (min N (U * V)), Real.log N * B₁ m := by
        refine Finset.sum_le_sum fun m hm => ?_
        have hm_mem := Finset.mem_Ioc.mp hm
        have hm_le_N : (m : ℝ) ≤ N := by exact_mod_cast hm_mem.2.trans (min_le_left _ _)
        have hlog_m : |vaughanVonMangoldtTypeICoeff U V m| ≤ Real.log N :=
          (abs_vaughanVonMangoldtTypeICoeff_le_log U V m).trans
            (Real.log_le_log (Nat.cast_pos.mpr hm_mem.1) hm_le_N)
        exact mul_le_mul hlog_m (hB₁ m hm) (norm_nonneg _) hlog_nonneg
    _ = Real.log N * ∑ m ∈ Ioc 0 (min N (U * V)), B₁ m := (Finset.mul_sum _ _ _).symm

private theorem norm_vaughan_typeI_log_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (N V : ℕ) (f : ℕ → E) {B₁ : ℕ → ℝ}
    (hB₁ : ∀ d ∈ Ioc 0 (min N V), ∀ t ∈ Ioc 0 (N / d), ‖∑ k ∈ Ioc 0 t, f (d * k)‖ ≤ B₁ d) :
    ‖∑ d ∈ Ioc 0 (min N V),
        (μ d : ℝ) • ∑ k ∈ Ioc 0 (N / d), Real.log k • f (d * k)‖ ≤
      2 * Real.log N * ∑ d ∈ Ioc 0 (min N V), B₁ d := by
  calc ‖∑ d ∈ Ioc 0 (min N V), (μ d : ℝ) • ∑ k ∈ Ioc 0 (N / d), Real.log k • f (d * k)‖
      ≤ ∑ d ∈ Ioc 0 (min N V),
          |(μ d : ℝ)| * ‖∑ k ∈ Ioc 0 (N / d), Real.log k • f (d * k)‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => ?_)
        rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ d ∈ Ioc 0 (min N V), 2 * Real.log N * B₁ d := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hd_mem := Finset.mem_Ioc.mp hd
        have hμ : |(μ d : ℝ)| ≤ 1 := by
          rw [← Int.cast_abs]
          exact_mod_cast (abs_moebius_le_one (n := d))
        have hpos : 0 < N / d := Nat.div_pos (hd_mem.2.trans (min_le_left _ _)) hd_mem.1
        have hstep := norm_sum_Ioc_log_smul_le (N / d) (fun k => f (d * k)) (hB₁ d hd)
        have habel : ‖∑ k ∈ Ioc 0 (N / d), Real.log k • f (d * k)‖ ≤ 2 * Real.log N * B₁ d := by
          refine hstep.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (Real.log_le_log (Nat.cast_pos.mpr hpos) (by exact_mod_cast Nat.div_le_self N d))
            (by norm_num)) ?_)
          exact (norm_nonneg _).trans (hB₁ d hd (N / d) (Finset.mem_Ioc.mpr ⟨hpos, le_rfl⟩))
        calc |(μ d : ℝ)| * ‖∑ k ∈ Ioc 0 (N / d), Real.log k • f (d * k)‖
            ≤ 1 * (2 * Real.log N * B₁ d) := mul_le_mul hμ habel (norm_nonneg _) zero_le_one
          _ = 2 * Real.log N * B₁ d := one_mul _
    _ = 2 * Real.log N * ∑ d ∈ Ioc 0 (min N V), B₁ d := (Finset.mul_sum _ _ _).symm

/-- Foundational step toward `#17963`: general Vaughan Type I / Type II reduction for
`∑ n ∈ Ioc 0 N, Λ n • f n` in a real normed space `E`, bounding the weighted prime sum in terms of
unweighted Type I partial-sum bounds `B₁` and dyadic Type II bilinear bounds `B₂` (after
[Vaughan1977]; [Davenport2000]; [IwaniecKowalski2004]). -/
theorem norm_sum_vonMangoldt_le_of_typeI_typeII {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (N U V : ℕ) (f : ℕ → E) (hf : ∀ n ∈ Ioc 0 (min N U), ‖f n‖ ≤ 1)
    {B₁ : ℕ → ℝ} {B₂ : ℕ → ℝ}
    (hB₁_lin : ∀ m ∈ Ioc 0 (min N (U * V)), ‖∑ k ∈ Ioc 0 (N / m), f (m * k)‖ ≤ B₁ m)
    (hB₁_log : ∀ d ∈ Ioc 0 (min N V), ∀ t ∈ Ioc 0 (N / d), ‖∑ k ∈ Ioc 0 t, f (d * k)‖ ≤ B₁ d)
    (hB₂ : ∀ j ∈ Icc (Nat.log 2 (U + 1)) (Nat.log 2 (N / (V + 1))),
      ‖∑ m ∈ dyadicBlock U (N / (V + 1)) j, Λ m •
        ∑ k ∈ Ioc V (N / m), vaughanTypeIICoeff (R := ℝ) V k • f (m * k)‖ ≤ B₂ j) :
    ‖∑ n ∈ Ioc 0 N, Λ n • f n‖ ≤
      (Real.log 4 + 4) * U +
        Real.log N * ∑ m ∈ Ioc 0 (min N (U * V)), B₁ m +
        2 * Real.log N * ∑ d ∈ Ioc 0 (min N V), B₁ d +
        ∑ j ∈ Icc (Nat.log 2 (U + 1)) (Nat.log 2 (N / (V + 1))), B₂ j := by
  rw [sum_Ioc_vonMangoldt_smul_eq_vaughan N U V f]
  have hhead := norm_vaughan_head_le N U hf
  have htI_lin := norm_vaughan_typeI_lin_le N U V f hB₁_lin
  have htI_log := norm_vaughan_typeI_log_le N V f hB₁_log
  have htII : ‖∑ m ∈ Ioc U (N / (V + 1)), Λ m •
        ∑ k ∈ Ioc V (N / m), vaughanTypeIICoeff (R := ℝ) V k • f (m * k)‖ ≤
      ∑ j ∈ Icc (Nat.log 2 (U + 1)) (Nat.log 2 (N / (V + 1))), B₂ j := by
    rw [sum_Ioc_eq_sum_dyadic]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum hB₂)
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add (norm_add_le _ _) le_rfl)) le_rfl).trans ?_)
  exact add_le_add (add_le_add (add_le_add hhead htI_lin) htI_log) htII

private example : dyadicBlock 0 0 0 = ∅ := by
  rw [dyadicBlock_def]
  simp

end Cslib.NumberTheory.VaughanIdentity
