/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

-- Adapted for Lean 4.32.2. See SOURCES.md for sources and changes.
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.ZMod.Units
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MeanSquare.Vaughan.Bilinear

namespace Cslib.NumberTheory.VaughanIdentity

open scoped ArithmeticFunction ArithmeticFunction.Moebius BigOperators
open ArithmeticFunction Finset

/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/
/-- Every harmonic number is nonnegative. -/
theorem harmonic_nonneg (n : ℕ) : 0 ≤ harmonic n :=
  Finset.sum_nonneg fun _ _ => by positivity

/-- Harmonic numbers are monotone in their index. -/
theorem harmonic_mono : Monotone harmonic :=
  fun _ _ hab => Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab) fun _ _ _ => by
    positivity

/-- `1 ≤ harmonic n` for `n ≠ 0`: the first term of the sum is `1`. -/
theorem one_le_harmonic {n : ℕ} (hn : n ≠ 0) : 1 ≤ harmonic n := by
  have h := harmonic_mono (Nat.one_le_iff_ne_zero.2 hn)
  rwa [harmonic_succ, harmonic_zero, zero_add, Nat.cast_one, inv_one] at h

/-- The cast of `harmonic n` to a division ring of characteristic zero is the sum
`∑ i ∈ Finset.range n, ((i : K) + 1)⁻¹`. -/
theorem cast_harmonic {K : Type*} [DivisionRing K] [CharZero K] (n : ℕ) :
    (harmonic n : K) = ∑ i ∈ Finset.range n, ((i : K) + 1)⁻¹ := by
  induction n with
  | zero => rw [harmonic_zero, Rat.cast_zero, Finset.sum_range_zero]
  | succ n ih =>
    rw [harmonic_succ, Rat.cast_add, ih, Finset.sum_range_succ, Rat.cast_inv, Rat.cast_natCast,
      Nat.cast_succ]



/-! ### Clamped reciprocal distance on `UnitAddCircle` -/

/-- Clamped reciprocal distance `min H (1 / (2 * ‖(θ : UnitAddCircle)‖))`, returning `H` when
`θ ∈ ℤ` (i.e. `(θ : UnitAddCircle) = 0`). -/
noncomputable def minInvDist (H θ : ℝ) : ℝ :=
  if (θ : UnitAddCircle) = 0 then H else min H (1 / (2 * ‖(θ : UnitAddCircle)‖))

theorem minInvDist_def (H θ : ℝ) :
    minInvDist H θ =
      if (θ : UnitAddCircle) = 0 then H else min H (1 / (2 * ‖(θ : UnitAddCircle)‖)) := by
  rfl

theorem minInvDist_nonneg {H : ℝ} (hH : 0 ≤ H) (θ : ℝ) : 0 ≤ minInvDist H θ := by
  unfold minInvDist
  split_ifs
  · exact hH
  · exact le_min hH (div_nonneg zero_le_one (mul_nonneg zero_le_two (norm_nonneg _)))

theorem minInvDist_le (H θ : ℝ) : minInvDist H θ ≤ H := by
  unfold minInvDist
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

theorem minInvDist_le_inv {H θ : ℝ} (hθ : (θ : UnitAddCircle) ≠ 0) :
    minInvDist H θ ≤ 1 / (2 * ‖(θ : UnitAddCircle)‖) := by
  unfold minInvDist
  simp only [hθ, ↓reduceIte]
  exact min_le_right _ _

theorem minInvDist_neg (H θ : ℝ) : minInvDist H (-θ) = minInvDist H θ := by
  unfold minInvDist
  simp only [AddCircle.coe_neg, neg_eq_zero, norm_neg]

theorem minInvDist_mono_left {H₁ H₂ : ℝ} (h : H₁ ≤ H₂) (θ : ℝ) :
    minInvDist H₁ θ ≤ minInvDist H₂ θ := by
  unfold minInvDist
  split_ifs
  · exact h
  · exact min_le_min_right _ h

/-! ### Geometric exponential sum bound -/

private lemma norm_unitAddCircle_sub_le (x y : ℝ) :
    ‖(x : UnitAddCircle)‖ - |x - y| ≤ ‖(y : UnitAddCircle)‖ := by
  have h1 : ‖(x : UnitAddCircle)‖ ≤ |x - (round y : ℝ)| :=
    UnitAddCircle.norm_eq.trans_le (round_le x (round y))
  have h2 : |x - (round y : ℝ)| ≤ |x - y| + ‖(y : UnitAddCircle)‖ := by
    rw [UnitAddCircle.norm_eq]
    simpa [sub_add_sub_cancel] using abs_add_le (x - y) (y - (round y : ℝ))
  linarith

theorem two_mul_norm_unitAddCircle_le_abs_sin (θ : ℝ) :
    2 * ‖(θ : UnitAddCircle)‖ ≤ |Real.sin (Real.pi * θ)| := by
  have hpi : Real.pi * θ = Real.pi * (θ - (round θ : ℝ)) + (round θ : ℝ) * Real.pi := by ring
  rw [hpi, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  have hnorm_half : ‖(θ : UnitAddCircle)‖ ≤ 1 / 2 := by
    simpa using AddCircle.norm_le_half_period (1 : ℝ) one_ne_zero (x := (θ : UnitAddCircle))
  have hbd : |Real.pi * (θ - (round θ : ℝ))| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos, ← UnitAddCircle.norm_eq]
    nlinarith [Real.pi_pos]
  have hsin := Real.mul_abs_le_abs_sin hbd
  rw [abs_mul, abs_of_pos Real.pi_pos, ← UnitAddCircle.norm_eq] at hsin
  calc 2 * ‖(θ : UnitAddCircle)‖ = 2 / Real.pi * (Real.pi * ‖(θ : UnitAddCircle)‖) := by
        field_simp [Real.pi_ne_zero]
    _ ≤ |Real.sin (Real.pi * (θ - (round θ : ℝ)))| := hsin

/-- Geometric exponential sum bound
`‖∑ n ∈ Ioc L R, (Real.fourierChar (θ * n) : ℂ)‖ ≤ minInvDist (R - L : ℕ) θ`, returning `0 ≤ ·`
when `R ≤ L` and `R - L` when `θ ∈ ℤ` (`(θ : UnitAddCircle) = 0`). -/
theorem norm_sum_Ioc_fourierChar_le_minInvDist (L R : ℕ) (θ : ℝ) :
    ‖∑ n ∈ Ioc L R, (Real.fourierChar (θ * n) : ℂ)‖ ≤ minInvDist ((R - L : ℕ) : ℝ) θ := by
  have hcard : ‖∑ n ∈ Ioc L R, (Real.fourierChar (θ * n) : ℂ)‖ ≤ ((R - L : ℕ) : ℝ) := by
    refine (norm_sum_le _ _).trans_eq ?_
    simp_rw [Circle.norm_coe]
    rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one]
  by_cases hθ : (θ : UnitAddCircle) = 0
  · unfold minInvDist
    simp only [hθ, ↓reduceIte]
    exact hcard
  · unfold minInvDist
    simp only [hθ, ↓reduceIte]
    refine le_min hcard ?_
    rcases le_or_gt R L with hRL | hLR
    · simp only [Finset.Ioc_eq_empty (not_lt.mpr hRL), Finset.sum_empty, norm_zero]
      exact div_nonneg zero_le_one (mul_nonneg zero_le_two (norm_nonneg _))
    · have hθ_pos : 0 < ‖(θ : UnitAddCircle)‖ := norm_pos_iff.mpr hθ
      have hsin_pos : 0 < 4 * ‖(θ : UnitAddCircle)‖ := mul_pos (by norm_num) hθ_pos
      have hden_ge : 4 * ‖(θ : UnitAddCircle)‖ ≤ ‖(Real.fourierChar θ : ℂ) - 1‖ := by
        rw [Real.fourierChar_apply, mul_comm _ Complex.I,
          Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_two,
          show (2 * Real.pi * θ) / 2 = Real.pi * θ by ring]
        linarith [two_mul_norm_unitAddCircle_le_abs_sin θ]
      have htel : ((Real.fourierChar θ : ℂ) - 1) *
            ∑ n ∈ Ioc L R, (Real.fourierChar (θ * n) : ℂ) =
          (Real.fourierChar (θ * ((R + 1 : ℕ) : ℝ)) : ℂ) -
            (Real.fourierChar (θ * ((L + 1 : ℕ) : ℝ)) : ℂ) := by
        let F : ℕ → ℂ := fun n => (Real.fourierChar (θ * n) : ℂ)
        have hstep : ∑ n ∈ Ioc L R, ((Real.fourierChar θ : ℂ) - 1) * F n =
            ∑ n ∈ Ioc L R, (F (n + 1) - F n) := Finset.sum_congr rfl fun n _ => by
          change ((Real.fourierChar θ : ℂ) - 1) * (Real.fourierChar (θ * n) : ℂ) =
            (Real.fourierChar (θ * ((n + 1 : ℕ) : ℝ)) : ℂ) - (Real.fourierChar (θ * n) : ℂ)
          rw [sub_mul, one_mul, ← Circle.coe_mul, ← Real.fourierChar.map_add_eq_mul,
            show θ + θ * (n : ℝ) = θ * ((n + 1 : ℕ) : ℝ) by push_cast; ring]
        rw [Finset.mul_sum]
        refine hstep.trans ?_
        rw [← Finset.Ico_succ_succ_eq_Ioc, Order.succ_eq_add_one, Order.succ_eq_add_one]
        simpa [F, Nat.succ_eq_add_one] using Finset.sum_Ico_sub F (Nat.succ_le_succ hLR.le)
      have hnum : ‖(Real.fourierChar θ : ℂ) - 1‖ *
          ‖∑ n ∈ Ioc L R, (Real.fourierChar (θ * n) : ℂ)‖ ≤ 2 := by
        rw [← norm_mul, htel]
        exact (norm_sub_le _ _).trans_eq (by simp; norm_num)
      calc ‖∑ n ∈ Ioc L R, (Real.fourierChar (θ * n) : ℂ)‖
          ≤ 2 / ‖(Real.fourierChar θ : ℂ) - 1‖ :=
            (le_div_iff₀' (lt_of_lt_of_le hsin_pos hden_ge)).mpr hnum
        _ ≤ 2 / (4 * ‖(θ : UnitAddCircle)‖) :=
            div_le_div_of_nonneg_left zero_le_two hsin_pos hden_ge
        _ = 1 / (2 * ‖(θ : UnitAddCircle)‖) := by ring

/-! ### Vinogradov fractional-part spacing lemmas -/

private def shiftRes (b a : ℤ) (q m : ℕ) : ℕ :=
  ((b + a * m : ℤ) : ZMod q).val

private theorem injOn_shiftRes {q : ℕ} (hq : 1 ≤ q) {a : ℤ}
    (hcop : Int.gcd a q = 1) (b : ℤ) (m₀ : ℕ) :
    Set.InjOn (shiftRes b a q) (Ioc m₀ (m₀ + q) : Set ℕ) := by
  have : NeZero q := ⟨by omega⟩
  have ha_unit : IsUnit (a : ZMod q) :=
    (ZMod.coe_int_isUnit_iff_isCoprime a q).mpr
      (Int.isCoprime_iff_gcd_eq_one.mpr (by simpa using hcop)).symm
  intro m₁ hm₁ m₂ hm₂ h
  simp only [Finset.mem_coe, Finset.mem_Ioc] at hm₁ hm₂
  have hZ : ((b + a * m₁ : ℤ) : ZMod q) = ((b + a * m₂ : ℤ) : ZMod q) :=
    ZMod.val_injective q h
  have hmul : (a : ZMod q) * (m₁ : ZMod q) = (a : ZMod q) * (m₂ : ZMod q) := by
    push_cast at hZ
    exact add_left_cancel hZ
  have hmZ : (m₁ : ZMod q) = (m₂ : ZMod q) := ha_unit.mul_left_cancel hmul
  rw [ZMod.natCast_eq_natCast_iff] at hmZ
  rcases le_or_gt m₁ m₂ with hle | hgt
  · have : m₂ - m₁ = 0 := Nat.eq_zero_of_dvd_of_lt ((Nat.modEq_iff_dvd' hle).mp hmZ) (by omega)
    omega
  · have : m₁ - m₂ = 0 :=
      Nat.eq_zero_of_dvd_of_lt ((Nat.modEq_iff_dvd' hgt.le).mp hmZ.symm) (by omega)
    omega

private theorem sum_Ioc_block_biject_range {q : ℕ} (hq : 1 ≤ q) {a : ℤ}
    (hcop : Int.gcd a q = 1) (b : ℤ) (m₀ : ℕ) (g : ℕ → ℝ) :
    ∑ m ∈ Ioc m₀ (m₀ + q), g (shiftRes b a q m) = ∑ r ∈ range q, g r := by
  have : NeZero q := ⟨by omega⟩
  have hinj := injOn_shiftRes hq hcop b m₀
  have himg : (Ioc m₀ (m₀ + q)).image (shiftRes b a q) = range q := by
    refine Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr fun m _ =>
      Finset.mem_range.mpr (ZMod.val_lt _)) ?_
    rw [Finset.card_image_of_injOn hinj, Nat.card_Ioc, Finset.card_range]
    omega
  rw [← himg, Finset.sum_image hinj]

private theorem norm_unitAddCircle_shiftRes_sub {q : ℕ} (hq : 1 ≤ q) (b a : ℤ) (m : ℕ) :
    ‖(((b + a * m : ℤ) : ℝ) / (q : ℝ) : UnitAddCircle)‖ =
      ((min (shiftRes b a q m) (q - shiftRes b a q m) : ℕ) : ℝ) / (q : ℝ) := by
  have : NeZero q := ⟨by omega⟩
  set r := shiftRes b a q m
  have hr_lt : r < q := ZMod.val_lt _
  have hdvd : (q : ℤ) ∣ (b + a * m : ℤ) - r := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast]
    have hval : ((r : ℕ) : ZMod q) = ((b + a * m : ℤ) : ZMod q) := ZMod.natCast_zmod_val _
    rw [hval, sub_self]
  obtain ⟨k, hk⟩ := hdvd
  have hreal : ((b + a * m : ℤ) : ℝ) / (q : ℝ) = (r : ℝ) / (q : ℝ) + (k : ℝ) := by
    have hq0 : (q : ℝ) ≠ 0 := by positivity
    field_simp [hq0]
    push_cast
    linarith [show (b:ℝ)+a*m-r=q*k by exact_mod_cast hk]
  rw [hreal, UnitAddCircle.norm_eq, round_add_intCast, Int.cast_add, add_sub_add_right_eq_sub,
    abs_sub_round_div_natCast_eq, Nat.mod_eq_of_lt hr_lt]

private theorem fiber_symm_card_le (q k : ℕ) :
    ((range q).filter (fun r => min r (q - r) = k)).card ≤ 2 := by
  have hsub : (range q).filter (fun r => min r (q - r) = k) ⊆ {k, q - k} := by
    intro r hr
    rw [Finset.mem_filter, Finset.mem_range] at hr
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

private theorem sum_range_symm_le_double (q k0 : ℕ) (f : ℕ → ℝ) (hf : ∀ k, 0 ≤ f k) :
    ∑ r ∈ (range q).filter (fun r => k0 ≤ min r (q - r)), f (min r (q - r)) ≤
      2 * ∑ k ∈ Icc k0 (q / 2), f k := by
  let S1 := (range q).filter (fun r => k0 ≤ min r (q - r))
  have hS1_sub : S1 ⊆
      (Icc k0 (q / 2)).biUnion (fun k => (range q).filter (fun r => min r (q - r) = k)) := by
    intro r hr
    rw [Finset.mem_filter, Finset.mem_range] at hr
    exact Finset.mem_biUnion.mpr ⟨min r (q - r), Finset.mem_Icc.mpr ⟨hr.2, by omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr.1, rfl⟩⟩
  calc ∑ r ∈ S1, f (min r (q - r))
      ≤ ∑ r ∈ (Icc k0 (q / 2)).biUnion
            (fun k => (range q).filter (fun r => min r (q - r) = k)), f (min r (q - r)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hS1_sub (fun r _ _ => hf _)
    _ = ∑ k ∈ Icc k0 (q / 2),
          ∑ r ∈ (range q).filter (fun r => min r (q - r) = k), f (min r (q - r)) := by
        refine Finset.sum_biUnion fun k₁ _ k₂ _ hne => Finset.disjoint_left.mpr fun r h1 h2 => ?_
        rw [Finset.mem_filter] at h1 h2
        exact hne (h1.2.symm.trans h2.2)
    _ ≤ ∑ k ∈ Icc k0 (q / 2), 2 * f k := by
        refine Finset.sum_le_sum fun k _ => ?_
        have hcon : ∑ r ∈ (range q).filter (fun r => min r (q - r) = k), f (min r (q - r)) =
            (((range q).filter (fun r => min r (q - r) = k)).card : ℝ) * f k := by
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_congr rfl fun r hr => by rw [(Finset.mem_filter.mp hr).2]
        rw [hcon]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast fiber_symm_card_le q k) (hf k)
    _ = 2 * ∑ k ∈ Icc k0 (q / 2), f k := (Finset.mul_sum _ _ _).symm

private theorem sum_range_symm_L1 (q : ℕ) (k0 : ℕ) (hk0 : 1 ≤ k0) (c : ℝ) (hc : 0 ≤ c) :
    ∑ r ∈ (range q).filter (fun r => k0 ≤ min r (q - r)),
        (c / ((min r (q - r) : ℕ) : ℝ)) ≤
      2 * c * (Real.log q + 1) := by
  have hharm : ∑ k ∈ Icc 1 (q / 2), (k : ℝ)⁻¹ ≤ Real.log q + 1 := by
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using
      (Rat.cast_le (K := ℝ).mpr (harmonic_mono (Nat.div_le_self q 2))).trans
        ((harmonic_le_one_add_log q).trans_eq (add_comm 1 _))
  calc ∑ r ∈ (range q).filter (fun r => k0 ≤ min r (q - r)), (c / ((min r (q - r) : ℕ) : ℝ))
      ≤ 2 * ∑ k ∈ Icc k0 (q / 2), (c / k) :=
        sum_range_symm_le_double q k0 (fun k => c / k) (fun _ => by positivity)
    _ = 2 * c * ∑ k ∈ Icc k0 (q / 2), (k : ℝ)⁻¹ := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
    _ ≤ 2 * c * ∑ k ∈ Icc 1 (q / 2), (k : ℝ)⁻¹ := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
          (fun k hk => Finset.mem_Icc.mpr ⟨hk0.trans (Finset.mem_Icc.mp hk).1,
            (Finset.mem_Icc.mp hk).2⟩) (fun _ _ _ => by positivity)) (by positivity)
    _ ≤ 2 * c * (Real.log q + 1) := mul_le_mul_of_nonneg_left hharm (by positivity)

private theorem minInvDist_le_of_shiftRes_approx (H : ℝ) (b₀ a : ℤ) {q : ℕ} (hq : 1 ≤ q) (m : ℕ)
    {α k : ℝ} (hk_pos : 0 < k)
    (hdiff : |α * m - ((b₀ + a * m : ℤ) : ℝ) / (q : ℝ)| ≤
      ((min (shiftRes b₀ a q m) (q - shiftRes b₀ a q m) : ℕ) : ℝ) / (q : ℝ) - k / (q : ℝ)) :
    minInvDist H (α * m) ≤ min H ((q : ℝ) / (2 * k)) := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have htri := norm_unitAddCircle_sub_le (((b₀ + a * m : ℤ) : ℝ) / (q : ℝ)) (α * m)
  rw [norm_unitAddCircle_shiftRes_sub hq b₀ a m, abs_sub_comm] at htri
  have hdist : k / (q : ℝ) ≤ ‖(α * (m : ℝ) : UnitAddCircle)‖ := (le_sub_comm.mp hdiff).trans htri
  have hne : (α * (m : ℝ) : UnitAddCircle) ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (div_pos hk_pos hq_pos) hdist)
  refine le_min (minInvDist_le H _) ((minInvDist_le_inv hne).trans ?_)
  rw [div_le_div_iff₀ (mul_pos zero_lt_two (norm_pos_iff.mpr hne)) (mul_pos zero_lt_two hk_pos)]
  linarith [(div_le_iff₀ hq_pos).mp hdist]

private theorem minInvDist_block_pointwise (H : ℝ) (m₀ : ℕ) {q : ℕ} (hq : 1 ≤ q) {a : ℤ}
    {α : ℝ} (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) {b₀ : ℤ}
    (hb₀ : b₀ = round ((α * m₀) * q) - a * m₀) {m : ℕ} (hm : m ∈ Ioc m₀ (m₀ + q)) :
    minInvDist H (α * m) ≤ if min (shiftRes b₀ a q m) (q - shiftRes b₀ a q m) < 2 then H
      else min H ((2 * q : ℝ) / ((min (shiftRes b₀ a q m) (q - shiftRes b₀ a q m) : ℕ) : ℝ)) := by
  rw [Finset.mem_Ioc] at hm
  split_ifs with hs
  · exact minInvDist_le H _
  · have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    set s := min (shiftRes b₀ a q m) (q - shiftRes b₀ a q m)
    have hs2 : (2 : ℝ) ≤ s := by exact_mod_cast (not_lt.mp hs)
    let b : ℤ := round ((α * m₀) * q)
    set j : ℕ := m - m₀
    have hdiff : |α * m - ((b₀ + a * m : ℤ) : ℝ) / q| ≤ 3 / (2 * q) := by
      have hb_eq : (b₀ + a * m : ℤ) = b + a * j := by
        dsimp only [b]; rw [hb₀, show (m : ℤ) = m₀ + j by omega]; ring
      rw [show α * m - ((b₀ + a * m : ℤ) : ℝ) / q =
          (α * m₀ * q - b) / q + (α - (a : ℝ) / q) * j by
        rw [hb_eq, show (m : ℝ) = (m₀ : ℝ) + j from by exact_mod_cast (by omega : m = m₀ + j)]
        push_cast
        field_simp [hq_pos.ne']
        ring]
      have h1 : |(α * m₀ * q - b) / q| ≤ (1 / 2) / q :=
        (abs_div _ _).trans_le ((abs_of_pos hq_pos).symm ▸
          div_le_div_of_nonneg_right (abs_sub_round _) hq_pos.le)
      have h2 : |(α - (a : ℝ) / q) * j| ≤ (1 / (q : ℝ) ^ 2) * q := by
        rw [abs_mul, Nat.abs_cast]
        exact mul_le_mul hα (by exact_mod_cast (by omega : j ≤ q))
          (Nat.cast_nonneg _) (by positivity)
      exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq
        (by field_simp [hq_pos.ne']; ring))
    have hle := minInvDist_le_of_shiftRes_approx H b₀ a hq m (k := (s : ℝ) / 4) (by positivity) <|
      hdiff.trans <| by
        rw [← sub_div, div_le_div_iff₀ (by positivity) hq_pos]
        nlinarith
    simpa [show (q : ℝ) / (2 * ((s : ℝ) / 4)) = (2 * q : ℝ) / s by
      field_simp [hq_pos.ne', (by linarith : (s : ℝ) ≠ 0)]
      ring] using hle

private theorem card_filter_min_lt_two_le (q : ℕ) :
    ((range q).filter (fun r => min r (q - r) < 2)).card ≤ 3 := by
  have hsub : (range q).filter (fun r => min r (q - r) < 2) ⊆ {0, 1, q - 1} := by
    intro r hr
    rw [Finset.mem_filter, Finset.mem_range] at hr
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  exact (Finset.card_le_card hsub).trans (Finset.card_le_three)

private theorem sum_Ioc_block_minInvDist_le {H : ℝ} (hH : 0 ≤ H) (m₀ : ℕ)
    {q : ℕ} (hq : 1 ≤ q) {a : ℤ} (hcop : Int.gcd a q = 1)
    {α : ℝ} (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) :
    ∑ m ∈ Ioc m₀ (m₀ + q), minInvDist H (α * m) ≤
      3 * H + 4 * q * (Real.log q + 1) := by
  let b₀ : ℤ := round ((α * m₀) * q) - a * m₀
  let f : ℕ → ℝ := fun r =>
    if min r (q - r) < 2 then H else (2 * q : ℝ) / ((min r (q - r) : ℕ) : ℝ)
  have hpt : ∀ m ∈ Ioc m₀ (m₀ + q), minInvDist H (α * m) ≤ f (shiftRes b₀ a q m) := fun m hm =>
    (minInvDist_block_pointwise H m₀ hq hα rfl hm).trans (by
      dsimp only [f]; split_ifs <;> [exact le_rfl; exact min_le_right _ _])
  have h1 : ∑ r ∈ (range q).filter (fun r => min r (q - r) < 2), f r ≤ 3 * H := by
    rw [Finset.sum_congr rfl fun r hr => ite_eq_left_iff.mpr fun h =>
        (h (Finset.mem_filter.mp hr).2).elim, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_filter_min_lt_two_le q) hH
  have h2 : ∑ r ∈ (range q).filter (fun r => ¬min r (q - r) < 2), f r ≤
      4 * q * (Real.log q + 1) := by
    rw [Finset.sum_congr rfl fun r hr => ite_eq_right_iff.mpr fun h =>
        ((Finset.mem_filter.mp hr).2 h).elim]
    refine ((Finset.sum_congr (Finset.ext fun r => by
        simp only [Finset.mem_filter, Finset.mem_range]; omega) fun _ _ => rfl).trans_le
      (sum_range_symm_L1 q 2 (by norm_num) (2 * q) (by positivity))).trans_eq (by ring)
  calc ∑ m ∈ Ioc m₀ (m₀ + q), minInvDist H (α * m)
      ≤ ∑ m ∈ Ioc m₀ (m₀ + q), f (shiftRes b₀ a q m) := Finset.sum_le_sum hpt
    _ = ∑ r ∈ range q, f r := sum_Ioc_block_biject_range hq hcop b₀ m₀ f
    _ = ∑ r ∈ (range q).filter (fun r => min r (q - r) < 2), f r +
          ∑ r ∈ (range q).filter (fun r => ¬min r (q - r) < 2), f r :=
        (Finset.sum_filter_add_sum_filter_not (range q) _ f).symm
    _ ≤ 3 * H + 4 * q * (Real.log q + 1) := add_le_add h1 h2

private theorem shiftRes_zero_injOn_and_sub {q : ℕ} (hq : 1 ≤ q) {a : ℤ}
    (hcop : Int.gcd a q = 1) :
    Set.InjOn (shiftRes 0 a q) (Ioc 0 (q / 2) : Set ℕ) ∧
      (Ioc 0 (q / 2)).image (shiftRes 0 a q) ⊆
        (range q).filter (fun r => 1 ≤ min r (q - r)) ∧
      ∀ m ∈ Ioc 0 (q / 2), 1 ≤ min (shiftRes 0 a q m) (q - shiftRes 0 a q m) := by
  have : NeZero q := ⟨by omega⟩
  have hinj : Set.InjOn (shiftRes 0 a q) (Ioc 0 (q / 2) : Set ℕ) :=
    (injOn_shiftRes hq hcop 0 0).mono
      (Finset.coe_subset.mpr (Finset.Ioc_subset_Ioc_right (by omega)))
  have h1 : ∀ m ∈ Ioc 0 (q / 2), 1 ≤ min (shiftRes 0 a q m) (q - shiftRes 0 a q m) := by
    intro m hm
    rw [Finset.mem_Ioc] at hm
    have hr_ne : shiftRes 0 a q m ≠ 0 := by
      intro h0
      have hZ : ((0 + a * m : ℤ) : ZMod q) = 0 :=
        ZMod.val_injective q (by simpa [shiftRes] using h0)
      rw [zero_add] at hZ
      have hdvd : (q : ℤ) ∣ a * m := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp hZ
      have hm_dvd : q ∣ m := Int.natCast_dvd_natCast.mp
        ((Int.isCoprime_iff_gcd_eq_one.mpr (by simpa using hcop)).symm.dvd_of_dvd_mul_left hdvd)
      have : q ≤ m := Nat.le_of_dvd hm.1 hm_dvd
      omega
    have hr_lt : shiftRes 0 a q m < q := ZMod.val_lt _
    omega
  refine ⟨hinj, fun r hr => ?_, h1⟩
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hr
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt _), h1 m hm⟩

private theorem half_block_pointwise (H : ℝ) {q : ℕ} (hq : 1 ≤ q)
    {a : ℤ} (hcop : Int.gcd a q = 1) {α : ℝ} (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    {m : ℕ} (hm : m ∈ Ioc 0 (q / 2)) :
    minInvDist H (α * m) ≤
      min H ((q : ℝ) / ((min (shiftRes 0 a q m) (q - shiftRes 0 a q m) : ℕ) : ℝ)) := by
  have hs1 : (1 : ℝ) ≤ min (shiftRes 0 a q m) (q - shiftRes 0 a q m) := by
    exact_mod_cast (shiftRes_zero_injOn_and_sub hq hcop).2.2 m hm
  rw [Finset.mem_Ioc] at hm
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  set s := min (shiftRes 0 a q m) (q - shiftRes 0 a q m)
  have hdiff : |α * m - ((0 + a * m : ℤ) : ℝ) / q| ≤ 1 / (2 * q) := by
    have hm_half : (m : ℝ) ≤ q / 2 := by linarith [show (2:ℝ)*m ≤ q by exact_mod_cast (by omega : 2*m ≤ q)]
    rw [zero_add, show α * m - ((a * m : ℤ) : ℝ) / q = (α - (a : ℝ) / q) * m by
      push_cast
      ring, abs_mul, Nat.abs_cast]
    exact (mul_le_mul hα hm_half (Nat.cast_nonneg _) (by positivity)).trans_eq
      (by field_simp [hq_pos.ne'])
  have hle := minInvDist_le_of_shiftRes_approx H 0 a hq m (k := (s : ℝ) / 2) (by linarith) <|
    hdiff.trans <| by
      rw [← sub_div, div_le_div_iff₀ (by positivity) hq_pos]
      nlinarith
  simpa [show (q : ℝ) / (2 * ((s : ℝ) / 2)) = (q : ℝ) / s by
    field_simp [(by linarith : (s : ℝ) ≠ 0)]] using hle

private theorem sum_Ioc_half_minInvDist_le (H : ℝ)
    {q : ℕ} (hq : 1 ≤ q) {a : ℤ} (hcop : Int.gcd a q = 1)
    {α : ℝ} (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) :
    ∑ m ∈ Ioc 0 (q / 2), minInvDist H (α * m) ≤ 2 * q * (Real.log q + 1) := by
  obtain ⟨hinj, hsub, _⟩ := shiftRes_zero_injOn_and_sub hq hcop
  calc ∑ m ∈ Ioc 0 (q / 2), minInvDist H (α * m)
      ≤ ∑ m ∈ Ioc 0 (q / 2),
          (q : ℝ) / ((min (shiftRes 0 a q m) (q - shiftRes 0 a q m) : ℕ) : ℝ) :=
        Finset.sum_le_sum fun m hm =>
          (half_block_pointwise H hq hcop hα hm).trans (min_le_right _ _)
    _ = ∑ r ∈ (Ioc 0 (q / 2)).image (shiftRes 0 a q), (q : ℝ) / ((min r (q - r) : ℕ) : ℝ) :=
        (Finset.sum_image (f := fun r : ℕ => (q : ℝ) / ((min r (q - r) : ℕ) : ℝ)) hinj).symm
    _ ≤ ∑ r ∈ (range q).filter (fun r => 1 ≤ min r (q - r)),
          (q : ℝ) / ((min r (q - r) : ℕ) : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ 2 * q * (Real.log q + 1) := sum_range_symm_L1 q 1 le_rfl q (Nat.cast_nonneg q)

private theorem sum_Ioc_le_sum_blocks {f : ℕ → ℝ} (hf : ∀ m, 0 ≤ f m) (L R q : ℕ) (hq : 1 ≤ q) :
    ∑ m ∈ Ioc L R, f m ≤
      ∑ b ∈ range ((R - L) / q + 1), ∑ m ∈ Ioc (L + b * q) (L + b * q + q), f m := by
  have hcov : Ioc L R ⊆
      (range ((R - L) / q + 1)).biUnion (fun b => Ioc (L + b * q) (L + b * q + q)) := by
    intro m hm
    rw [Finset.mem_Ioc] at hm
    rw [Finset.mem_biUnion]
    refine ⟨(m - L - 1) / q,
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))),
      Finset.mem_Ioc.mpr ⟨?_, ?_⟩⟩
    · have := Nat.div_mul_le_self (m - L - 1) q
      omega
    · have h1 := Nat.lt_mul_div_succ (m - L - 1) hq
      rw [mul_add, mul_one, mul_comm q] at h1
      omega
  calc ∑ m ∈ Ioc L R, f m
      ≤ ∑ m ∈ (range ((R - L) / q + 1)).biUnion
            (fun b => Ioc (L + b * q) (L + b * q + q)), f m :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov (fun m _ _ => hf m)
    _ = ∑ b ∈ range ((R - L) / q + 1), ∑ m ∈ Ioc (L + b * q) (L + b * q + q), f m := by
        refine Finset.sum_biUnion fun b₁ _ b₂ _ hne => Finset.disjoint_left.mpr fun m h1 h2 => ?_
        rw [Finset.mem_Ioc] at h1 h2
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : b₁ * q + q ≤ b₂ * q := by nlinarith
          omega
        · have : b₂ * q + q ≤ b₁ * q := by nlinarith
          omega

/-- Foundational step toward `#17963`: Vinogradov spacing bound for constant height `H` over
`Ioc 0 M` (after [Davenport2000]; [IwaniecKowalski2004]). -/
theorem sum_Ioc_minInvDist_const_le (M : ℕ) {H : ℝ} (hH : 0 ≤ H)
    {q : ℕ} (hq : 1 ≤ q) {a : ℤ} (hcop : Int.gcd a q = 1)
    {α : ℝ} (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) :
    ∑ m ∈ Ioc 0 M, minInvDist H (α * m) ≤
      4 * ((M / q : ℕ) + 1 : ℝ) * (H + q * (Real.log q + 1)) := by
  calc ∑ m ∈ Ioc 0 M, minInvDist H (α * m)
      ≤ ∑ b ∈ range (M / q + 1), ∑ m ∈ Ioc (0 + b * q) (0 + b * q + q), minInvDist H (α * m) := by
        simpa only [Nat.sub_zero] using
          sum_Ioc_le_sum_blocks (fun m => minInvDist_nonneg hH (α * m)) 0 M q hq
    _ ≤ ∑ _b ∈ range (M / q + 1), (3 * H + 4 * q * (Real.log q + 1)) :=
        Finset.sum_le_sum fun b _ => sum_Ioc_block_minInvDist_le hH (0 + b * q) hq hcop hα
    _ = ((M / q + 1 : ℕ) : ℝ) * (3 * H + 4 * q * (Real.log q + 1)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ 4 * ((M / q : ℕ) + 1 : ℝ) * (H + q * (Real.log q + 1)) := by
        have hlog : 0 ≤ Real.log q := Real.log_natCast_nonneg q
        push_cast; nlinarith [hlog]

private theorem log_cast_add_one_le {k N : ℕ} (hkN : k ≤ N) :
    0 ≤ Real.log k + 1 ∧ Real.log k + 1 ≤ Real.log N + 1 := by
  refine ⟨by linarith [Real.log_natCast_nonneg k], ?_⟩
  rcases eq_or_ne k 0 with rfl | hk0
  · simp only [CharP.cast_eq_zero, Real.log_zero, zero_add, le_add_iff_nonneg_left]
    exact Real.log_natCast_nonneg N
  · linarith [Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)) (Nat.cast_le.mpr hkN)]

private theorem sum_Ioc_minInvDist_div_tail_le (M q : ℕ) {X : ℝ} (hX : 0 ≤ X)
    (hq : 1 ≤ q) {a : ℤ} (hcop : Int.gcd a q = 1)
    {α : ℝ} (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) :
    ∑ m ∈ Ioc q M, minInvDist (X / m) (α * m) ≤
      3 * (X / q) * (Real.log M + 1) + 4 * M * (Real.log q + 1) := by
  have hlog_q : 0 ≤ Real.log q + 1 := by linarith [Real.log_natCast_nonneg q]
  have hlog_M : 0 ≤ Real.log M + 1 := by linarith [Real.log_natCast_nonneg M]
  rcases le_or_gt M q with hMq | hqM
  · rw [Finset.Ioc_eq_empty (not_lt.mpr hMq), Finset.sum_empty]
    positivity
  · have hK_le : (M - q) / q + 1 ≤ M / q := by
      rw [← Nat.add_div_right (M - q) hq, Nat.sub_add_cancel hqM.le]
    have hMqR : (((M - q) / q + 1 : ℕ) : ℝ) * q ≤ M := by
      exact_mod_cast (Nat.mul_le_mul_right q hK_le).trans (Nat.div_mul_le_self M q)
    have hsum_inv : ∑ b ∈ range ((M - q) / q + 1), ((b + 1 : ℕ) : ℝ)⁻¹ ≤ Real.log M + 1 := by
      simp_rw [Nat.cast_add, Nat.cast_one]
      rw [← cast_harmonic]
      exact (Rat.cast_le.mpr (harmonic_mono (hK_le.trans (Nat.div_le_self M q)))).trans
        ((harmonic_le_one_add_log M).trans_eq (add_comm 1 _))
    have hblk : ∀ b ∈ range ((M - q) / q + 1),
        ∑ m ∈ Ioc (q + b * q) (q + b * q + q), minInvDist (X / m) (α * m) ≤
          3 * (X / ((b + 1 : ℝ) * q)) + 4 * q * (Real.log q + 1) := fun b _ =>
      (Finset.sum_le_sum fun m hm => minInvDist_mono_left (div_le_div_of_nonneg_left hX
        (by positivity) (by have hh : (q:ℝ)+b*q < m := by exact_mod_cast (Finset.mem_Ioc.mp hm).1
                            linarith)) _).trans
        (sum_Ioc_block_minInvDist_le (H := X / ((b + 1 : ℝ) * q)) (by positivity) (q + b * q)
          hq hcop hα)
    refine ((sum_Ioc_le_sum_blocks (fun m => minInvDist_nonneg
        (div_nonneg hX (Nat.cast_nonneg m)) _) q M q hq).trans
      (Finset.sum_le_sum hblk)).trans ?_
    have h3 : ∑ b ∈ range ((M - q) / q + 1), 3 * (X / ((b + 1 : ℝ) * q)) =
        3 * (X / q) * ∑ b ∈ range ((M - q) / q + 1), ((b + 1 : ℕ) : ℝ)⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Nat.cast_add, Nat.cast_one, div_eq_mul_inv, mul_inv]
      ring
    rw [Finset.sum_add_distrib, h3, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    calc _ = 3 * (X / q) * ∑ b ∈ range ((M - q) / q + 1), ((b + 1 : ℕ) : ℝ)⁻¹ +
          4 * ((((M - q) / q + 1 : ℕ) : ℝ) * q) * (Real.log q + 1) := by ring
      _ ≤ 3 * (X / q) * (Real.log M + 1) + 4 * M * (Real.log q + 1) := by gcongr

/-- Foundational step toward `#17963`: Vinogradov spacing bound for reciprocal heights `X / m`
over `Ioc 0 M` (after [Davenport2000]; [IwaniecKowalski2004]). -/
theorem sum_Ioc_minInvDist_div_le (M : ℕ) {X : ℝ} (hX : 0 ≤ X)
    {q : ℕ} (hq : 1 ≤ q) {a : ℤ} (hcop : Int.gcd a q = 1)
    {α : ℝ} (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) :
    ∑ m ∈ Ioc 0 M, minInvDist (X / m) (α * m) ≤
      10 * (X / q + M + q) * (Real.log (max (M : ℝ) q) + 1) := by
  let LM := Real.log (max (M : ℝ) q) + 1
  have hlog_Mq : 1 ≤ LM :=
    le_add_of_nonneg_left (Real.log_nonneg (le_max_of_le_right (Nat.one_le_cast.mpr hq)))
  have hlog_q_le : Real.log q + 1 ≤ LM := by
    linarith [Real.log_le_log (Nat.cast_pos.mpr hq) (le_max_right (M : ℝ) q)]
  have hlog_M_le : Real.log M + 1 ≤ LM := by
    rcases eq_or_ne M 0 with rfl | hM
    · simpa [LM] using hlog_Mq
    · linarith [Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM)) (le_max_left (M : ℝ) q)]
  have hpart1 :=
    ((Finset.sum_le_sum fun m hm => minInvDist_mono_left (div_le_self hX
      (Nat.one_le_cast.mpr (Finset.mem_Ioc.mp hm).1)) _).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc_right (min_le_right M _))
        fun _ _ _ => minInvDist_nonneg hX _)).trans (sum_Ioc_half_minInvDist_le X hq hcop hα)
  have hpart2 : ∑ m ∈ Ioc (min M (q / 2)) (min M q), minInvDist (X / m) (α * m) ≤
      6 * (X / q) + 4 * q * (Real.log q + 1) := by
    refine (Finset.sum_le_sum fun m hm => minInvDist_mono_left ?_ _).trans
      ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc (Nat.zero_le _)
        ((min_le_right _ _).trans (by omega))) fun _ _ _ => minInvDist_nonneg
        (by positivity) _).trans ((sum_Ioc_block_minInvDist_le (H := 2 * X / q)
        (by positivity) 0 hq hcop hα).trans_eq (by ring)))
    have := Finset.mem_Ioc.mp hm
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr (by omega)) (by positivity)]
    nlinarith [show (q:ℝ) ≤ 2*m by exact_mod_cast (by omega : q ≤ 2*m)]
  have hpart3 : ∑ m ∈ Ioc (min M q) M, minInvDist (X / m) (α * m) ≤
      3 * (X / q) * (Real.log M + 1) + 4 * M * (Real.log q + 1) := by
    rw [show Ioc (min M q) M = Ioc q M from Finset.ext fun _ => by
      simp only [Finset.mem_Ioc]
      omega]
    exact sum_Ioc_minInvDist_div_tail_le M q hX hq hcop hα
  rw [← Finset.sum_Ioc_consecutive _ (Nat.zero_le (min M q)) (min_le_left M q),
    ← Finset.sum_Ioc_consecutive _ (Nat.zero_le (min M (q / 2))) (min_le_min_left M (by omega))]
  nlinarith [hpart1, hpart2, hpart3, hlog_Mq, hlog_q_le, hlog_M_le,
    div_nonneg hX (Nat.cast_nonneg q), (Nat.cast_nonneg M : (0 : ℝ) ≤ M),
    (Nat.cast_nonneg q : (0 : ℝ) ≤ q)]

/-! ### Vaughan–Vinogradov exponential sum bounds -/

private theorem nat_log2_add_one_le (N : ℕ) : (Nat.log 2 N : ℝ) + 1 ≤ 2 * (Real.log N + 1) := by
  have h1 : (Nat.log 2 N : ℝ) ≤ Real.log N / Real.log 2 := by
    simpa only [← Real.log_div_log, Nat.cast_ofNat] using Real.natLog_le_logb N 2
  have h2 : Real.log N / Real.log 2 ≤ 2 * Real.log N := by
    rw [div_le_iff₀ (by linarith [Real.log_two_gt_d9])]
    nlinarith [Real.log_two_gt_d9, Real.log_natCast_nonneg N]
  linarith

private theorem sum_Ioc_minInvDist_diff_le (R₀ V K₀ k₁ : ℕ) (hk₁ : k₁ ∈ Ioc V K₀) (α : ℝ) :
    ∑ k₂ ∈ Ioc V K₀, minInvDist R₀ (α * ((k₁ : ℝ) - k₂)) ≤
      R₀ + 2 * ∑ h ∈ Ioc 0 K₀, minInvDist R₀ (α * h) := by
  have hk₁_mem := Finset.mem_Ioc.mp hk₁
  have hmap : ∀ (s : Finset ℕ) (g : ℕ → ℕ), Set.InjOn g (s : Set ℕ) → s.image g ⊆ Ioc 0 K₀ →
      (∀ k₂ ∈ s, minInvDist R₀ (α * ((k₁ : ℝ) - k₂)) = minInvDist R₀ (α * (g k₂ : ℝ))) →
      ∑ k₂ ∈ s, minInvDist R₀ (α * ((k₁ : ℝ) - k₂)) ≤ ∑ h ∈ Ioc 0 K₀, minInvDist R₀ (α * h) :=
    fun s g hinj hsub heq => (Finset.sum_congr rfl heq).trans_le
      ((Finset.sum_image (f := fun h : ℕ => minInvDist R₀ (α * (h : ℝ))) hinj).symm ▸
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => minInvDist_nonneg
          (Nat.cast_nonneg _) _)
  have hlo := hmap ((Ioc V K₀).filter (· < k₁)) (fun k₂ => k₁ - k₂)
    (fun _ hx _ hy hxy => by
      dsimp only at hxy
      have := (Finset.mem_filter.mp hx).2; have := (Finset.mem_filter.mp hy).2; omega)
    (Finset.image_subset_iff.mpr fun k₂ hk₂ =>
      Finset.mem_Ioc.mpr ⟨Nat.sub_pos_of_lt (Finset.mem_filter.mp hk₂).2,
        (Nat.sub_le k₁ k₂).trans hk₁_mem.2⟩)
    fun k₂ hk₂ => by rw [Nat.cast_sub (Finset.mem_filter.mp hk₂).2.le]
  have hhi := hmap ((Ioc V K₀).filter (k₁ < ·)) (fun k₂ => k₂ - k₁)
    (fun _ hx _ hy hxy => by
      dsimp only at hxy
      have := (Finset.mem_filter.mp hx).2; have := (Finset.mem_filter.mp hy).2; omega)
    (Finset.image_subset_iff.mpr fun k₂ hk₂ =>
      Finset.mem_Ioc.mpr ⟨Nat.sub_pos_of_lt (Finset.mem_filter.mp hk₂).2,
        (Nat.sub_le k₂ k₁).trans (Finset.mem_Ioc.mp (Finset.mem_filter.mp hk₂).1).2⟩)
    fun k₂ hk₂ => by rw [← minInvDist_neg (R₀ : ℝ), ← mul_neg, neg_sub,
      Nat.cast_sub (Finset.mem_filter.mp hk₂).2.le]
  have hdiag : ∑ k₂ ∈ Ioc V K₀, minInvDist R₀ (α * ((k₁ : ℝ) - k₂)) =
      minInvDist R₀ (α * ((k₁ : ℝ) - k₁)) + (∑ k₂ ∈ (Ioc V K₀).filter (· < k₁),
        minInvDist R₀ (α * ((k₁ : ℝ) - k₂)) + ∑ k₂ ∈ (Ioc V K₀).filter (k₁ < ·),
        minInvDist R₀ (α * ((k₁ : ℝ) - k₂))) := by
    rw [← Finset.sum_union (Finset.disjoint_left.mpr fun _ a b =>
      lt_asymm (Finset.mem_filter.mp a).2 (Finset.mem_filter.mp b).2),
      show (Ioc V K₀).filter (· < k₁) ∪ (Ioc V K₀).filter (k₁ < ·) = (Ioc V K₀).erase k₁ from
        Finset.ext fun k₂ => by
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_erase, Finset.mem_Ioc]; omega]
    exact (Finset.add_sum_erase (Ioc V K₀) _ hk₁).symm
  linarith [hdiag, minInvDist_le (R₀ : ℝ) (α * ((k₁ : ℝ) - k₁))]

/-- Foundational step toward `#17963`: Type II bilinear exponential sum bound via Cauchy–Schwarz
dispersion and Vinogradov spacing (after [Davenport2000]; [IwaniecKowalski2004]; [Vaughan1997]),
bounding `∑_{L₀ < m ≤ R₀} ∑_{V < k ≤ N/m} α_coeff m * β_coeff k * Real.fourierChar (α * m * k)`. -/
theorem norm_bilinear_typeII_fourierChar_le (L₀ R₀ V N q : ℕ) (hq : 1 ≤ q)
    {a : ℤ} (hcop : Int.gcd a q = 1) {α : ℝ} (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    (α_coeff β_coeff : ℕ → ℂ) :
    ‖∑ m ∈ Ioc L₀ R₀, α_coeff m * ∑ k ∈ Ioc V (N / m),
        β_coeff k * (Real.fourierChar (α * (m * k)) : ℂ)‖ ≤
      Real.sqrt ((∑ m ∈ Ioc L₀ R₀, ‖α_coeff m‖ ^ 2) *
        (∑ k ∈ Ioc V (N / (L₀ + 1)), ‖β_coeff k‖ ^ 2) *
        (R₀ + 8 * ((N / (L₀ + 1) : ℕ) / (q : ℝ) + 1) * (R₀ + q * (Real.log q + 1)))) := by
  set K₀ := N / (L₀ + 1)
  simp_rw [← Nat.cast_mul]
  refine norm_bilinear_typeII_le_of_inner L₀ R₀ V N α_coeff β_coeff
    (fun n => (Real.fourierChar (α * n) : ℂ))
    (D := (R₀ : ℝ) + 8 * ((K₀ : ℝ) / q + 1) * (R₀ + q * (Real.log q + 1))) (fun k₁ hk₁ => ?_)
  have hconst := sum_Ioc_minInvDist_const_le K₀ (H := (R₀ : ℝ)) (Nat.cast_nonneg _) hq hcop hα
  have hK₀_q : ((K₀ / q : ℕ) : ℝ) ≤ (K₀ : ℝ) / q := Nat.cast_div_le
  have hRq_nn : 0 ≤ (R₀ : ℝ) + q * (Real.log q + 1) := add_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) (by linarith [Real.log_natCast_nonneg q]))
  calc ∑ k₂ ∈ Ioc V K₀, _
      ≤ ∑ k₂ ∈ Ioc V K₀, minInvDist R₀ (α * ((k₁ : ℝ) - k₂)) := Finset.sum_le_sum fun k₂ _ => by
        simp_rw [Circle.star_addChar, ← Circle.coe_mul, ← Real.fourierChar.map_add_eq_mul,
          show ∀ m : ℕ, α * ((m * k₁ : ℕ) : ℝ) + -(α * ((m * k₂ : ℕ) : ℝ)) =
            α * ((k₁ : ℝ) - k₂) * m from fun m => by push_cast; ring]
        exact (norm_sum_Ioc_fourierChar_le_minInvDist _ _ _).trans (minInvDist_mono_left
          (Nat.cast_le.mpr ((Nat.sub_le _ L₀).trans (min_le_left R₀ _))) _)
    _ ≤ R₀ + 2 * ∑ h ∈ Ioc 0 K₀, minInvDist R₀ (α * h) :=
        sum_Ioc_minInvDist_diff_le R₀ V K₀ k₁ hk₁ α
    _ ≤ R₀ + 2 * (4 * ((K₀ / q : ℕ) + 1 : ℝ) * (R₀ + q * (Real.log q + 1))) := by gcongr
    _ ≤ R₀ + 8 * ((K₀ : ℝ) / q + 1) * (R₀ + q * (Real.log q + 1)) := by nlinarith

private theorem rpow_le_E_sq_triple (N q : ℕ) {K E : ℝ} (hK : 0 ≤ K)
    (hE : E = (N : ℝ) / Real.sqrt q + Real.sqrt (N * K) + Real.sqrt (N * q)) :
    (N : ℝ) * K ≤ E ^ 2 ∧ (N : ℝ) ^ 2 / q ≤ E ^ 2 ∧ (N : ℝ) * q ≤ E ^ 2 := by
  have hNK : Real.sqrt (N * K) ≤ E := by
    rw [hE]
    linarith [div_nonneg (Nat.cast_nonneg N) (Real.sqrt_nonneg q), Real.sqrt_nonneg (N * q)]
  have hNdiv : (N : ℝ) / Real.sqrt q ≤ E := by
    rw [hE]
    linarith [Real.sqrt_nonneg (N * K), Real.sqrt_nonneg (N * q)]
  have hNq : Real.sqrt (N * q) ≤ E := by
    rw [hE]
    linarith [div_nonneg (Nat.cast_nonneg N) (Real.sqrt_nonneg q), Real.sqrt_nonneg (N * K)]
  refine ⟨(Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg N) hK)).symm.trans_le
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) hNK 2), ?_,
    (Real.sq_sqrt (by positivity)).symm.trans_le (pow_le_pow_left₀ (Real.sqrt_nonneg _) hNq 2)⟩
  calc (N : ℝ) ^ 2 / q = ((N : ℝ) / Real.sqrt q) ^ 2 := by
        rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg q)]
    _ ≤ E ^ 2 := pow_le_pow_left₀ (by positivity) hNdiv 2

private theorem vaughan_cutoff_bounds {N : ℕ} (hN : 1 ≤ N) {α β τ θ : ℝ}
    (hsum : α + β = 1) (h2α : 2 * α = τ) (h1β : (1 + β) / 2 = θ) :
    let U := Nat.floor ((N : ℝ) ^ α)
    (U : ℝ) ≤ (N : ℝ) ^ α ∧ ((U * U : ℕ) : ℝ) ≤ (N : ℝ) ^ τ ∧
      ((N / (U + 1) : ℕ) : ℝ) ≤ (N : ℝ) ^ β ∧
      Real.sqrt (N * (N : ℝ) ^ β) = (N : ℝ) ^ θ := by
  intro U
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have hU_le : (U : ℝ) ≤ (N : ℝ) ^ α := Nat.floor_le (by positivity)
  have hU_gt : (N : ℝ) ^ α < (U : ℝ) + 1 := Nat.lt_floor_add_one _
  refine ⟨hU_le, ?_, ?_, ?_⟩
  · push_cast
    exact (mul_le_mul hU_le hU_le (Nat.cast_nonneg _) (by positivity)).trans_eq
      (by rw [← Real.rpow_add hN_pos, ← two_mul, h2α])
  · calc ((N / (U + 1) : ℕ) : ℝ) ≤ (N : ℝ) / ((U : ℝ) + 1) :=
        Nat.cast_div_le.trans_eq (by push_cast; rfl)
      _ ≤ (N : ℝ) / (N : ℝ) ^ α := div_le_div_of_nonneg_left hN_pos.le (by positivity) hU_gt.le
      _ = (N : ℝ) ^ β := by
          rw [div_eq_iff (Real.rpow_pos_of_pos hN_pos _).ne', ← Real.rpow_add hN_pos, add_comm,
            hsum, Real.rpow_one]
  · rw [← h1β, show (N : ℝ) * (N : ℝ) ^ β = ((N : ℝ) ^ ((1 + β) / 2)) ^ 2 by
      calc (N : ℝ) * (N : ℝ) ^ β = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ β := by rw [Real.rpow_one]
        _ = (N : ℝ) ^ (1 + β) := (Real.rpow_add hN_pos _ _).symm
        _ = ((N : ℝ) ^ ((1 + β) / 2)) ^ 2 := by rw [sq, ← Real.rpow_add hN_pos]; congr 1; ring]
    exact Real.sqrt_sq (by positivity)

private theorem norm_fourierChar_of_cutoff_regime {N q deg : ℕ} (hN : 1 ≤ N)
    {C c0 θ : ℝ} (hC : 0 ≤ C) (hCc0 : C ≤ c0) {z : ℂ} (htriv : ‖z‖ ≤ C * N)
    (hbig : q ≤ N → 1 ≤ Real.log N + 1 →
      ‖z‖ ≤ c0 * ((N : ℝ) / Real.sqrt q + (N : ℝ) ^ θ + Real.sqrt (N * q)) *
        (Real.log N + 1) ^ deg) :
    ‖z‖ ≤ c0 * ((N : ℝ) / Real.sqrt q + (N : ℝ) ^ θ + Real.sqrt (N * q)) *
      (Real.log N + 1) ^ deg := by
  have hL1 : 1 ≤ Real.log N + 1 := by linarith [Real.log_natCast_nonneg N]
  by_cases hNq : N < q
  · have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
    let E : ℝ := (N : ℝ) / Real.sqrt q + (N : ℝ) ^ θ + Real.sqrt (N * q)
    have hE_nn : 0 ≤ E := by positivity
    have hNE : (N : ℝ) ≤ E := by
      have hsq : (N : ℝ) ≤ Real.sqrt (N * q) := by
        refine Real.le_sqrt_of_sq_le ?_
        rw [sq]
        exact_mod_cast Nat.mul_le_mul_left N hNq.le
      dsimp only [E]
      linarith [div_nonneg hN_pos.le (Real.sqrt_nonneg q), Real.rpow_nonneg hN_pos.le θ]
    exact (htriv.trans (mul_le_mul hCc0 hNE hN_pos.le (hC.trans hCc0))).trans
      (le_mul_of_one_le_right (mul_nonneg (hC.trans hCc0) hE_nn) (one_le_pow₀ hL1))
  · exact hbig (not_lt.mp hNq) hL1

private theorem sum_Ioc_complex_ofReal_norm_sq_le (L R : ℕ) (g : ℕ → ℝ) :
    ∑ m ∈ Ioc L R, ‖(g m : ℂ)‖ ^ 2 ≤ ∑ m ∈ Ioc 0 R, g m ^ 2 := by
  exact (Finset.sum_congr rfl fun m _ => by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]).trans_le
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc (Nat.zero_le _) le_rfl)
      fun _ _ _ => sq_nonneg _)

private theorem cast_U_le_E {N q U : ℕ} (hN : 1 ≤ N) {α θ : ℝ} (hαθ : α ≤ θ)
    (hU : (U : ℝ) ≤ (N : ℝ) ^ α) :
    (U : ℝ) ≤ (N : ℝ) / Real.sqrt q + (N : ℝ) ^ θ + Real.sqrt (N * q) := by
  have h1 : (U : ℝ) ≤ (N : ℝ) ^ θ := hU.trans (Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast hN) hαθ)
  linarith [div_nonneg (Nat.cast_nonneg N) (Real.sqrt_nonneg q), Real.sqrt_nonneg (N * q)]

private theorem card_Icc_le_two_log {a b N : ℕ} (hb : b ≤ Nat.log 2 N) :
    ((Icc a b).card : ℝ) ≤ 2 * (Real.log N + 1) := by
  have hle : (Icc a b).card ≤ Nat.log 2 N + 1 := by simp only [Nat.card_Icc]; omega
  exact (by exact_mod_cast hle : ((Icc a b).card : ℝ) ≤ (Nat.log 2 N : ℝ) + 1).trans
    (nat_log2_add_one_le N)

private theorem norm_sum_dyadic_vaughan_typeII_fourierChar_le (N U V q : ℕ)
    (hq : 1 ≤ q) (hqN : q ≤ N)
    {a : ℤ} (hcop : Int.gcd a q = 1) {α : ℝ} (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    {c : ℕ → ℝ} {A_sq K_max : ℝ} (hA_sq : 0 ≤ A_sq)
    (hUV : ((N / (V + 1) : ℕ) : ℝ) ≤ K_max ∧ ((N / (U + 1) : ℕ) : ℝ) ≤ K_max)
    (hc_sq : ∀ R, R ≤ N / (V + 1) → ∑ m ∈ Ioc 0 R, (c m) ^ 2 ≤ A_sq * R) :
    ∑ j ∈ Icc (Nat.log 2 (U + 1)) (Nat.log 2 (N / (V + 1))),
        ‖∑ m ∈ dyadicBlock U (N / (V + 1)) j, (c m : ℂ) *
          ∑ k ∈ Ioc V (N / m), (vaughanTypeIICoeff (R := ℝ) V k : ℂ) *
            (Real.fourierChar (α * (m * k)) : ℂ)‖ ≤
      2 * Real.sqrt (82 * A_sq) *
        ((N : ℝ) / Real.sqrt q + Real.sqrt (N * K_max) + Real.sqrt (N * q)) *
        (Real.log N + 1) ^ 3 := by
  let E : ℝ := (N : ℝ) / Real.sqrt q + Real.sqrt (N * K_max) + Real.sqrt (N * q)
  let L : ℝ := Real.log N + 1
  have hL1 : 1 ≤ L := by linarith [Real.log_natCast_nonneg N]
  obtain ⟨hlogq, hlog_q⟩ := log_cast_add_one_le hqN
  have hE_terms := rpow_le_E_sq_triple N q ((Nat.cast_nonneg _).trans hUV.1) (rfl : E = _)
  have hterm : ∀ j ∈ Icc (Nat.log 2 (U + 1)) (Nat.log 2 (N / (V + 1))),
      ‖∑ m ∈ dyadicBlock U (N / (V + 1)) j, (c m : ℂ) *
          ∑ k ∈ Ioc V (N / m), (vaughanTypeIICoeff (R := ℝ) V k : ℂ) *
            (Real.fourierChar (α * (m * k)) : ℂ)‖ ≤
        Real.sqrt (82 * A_sq) * E * L ^ 2 := by
    intro j _
    set L₀ := max U (2 ^ j - 1)
    set R₀ := min (N / (V + 1)) (2 ^ (j + 1) - 1)
    rw [dyadicBlock_def U (N / (V + 1)) j]
    rcases le_or_gt R₀ L₀ with hRL | hLR
    · rw [Finset.Ioc_eq_empty (not_lt.mpr hRL), Finset.sum_empty, norm_zero]
      positivity
    · set K₀ := N / (L₀ + 1)
      have hR₀K₀ : (R₀ : ℝ) * K₀ ≤ 2 * N := by exact_mod_cast (Nat.mul_le_mul_right K₀
        (dyadicBlock_right_le_double U _ j)).trans ((Nat.mul_le_mul_left 2
        (Nat.mul_div_le N (L₀ + 1))).trans_eq' (mul_assoc 2 (L₀ + 1) K₀).symm)
      have hα_sq := (sum_Ioc_complex_ofReal_norm_sq_le L₀ R₀ c).trans (hc_sq R₀ (min_le_left _ _))
      have hlog_K₀ : 0 ≤ Real.log K₀ + 1 ∧ Real.log K₀ + 1 ≤ Real.log N + 1 :=
        log_cast_add_one_le (Nat.div_le_self N (L₀ + 1))
      have hβ_sq : ∑ k ∈ Ioc V K₀, ‖(vaughanTypeIICoeff (R := ℝ) V k : ℂ)‖ ^ 2 ≤ K₀ * L ^ 3 :=
        ((sum_Ioc_complex_ofReal_norm_sq_le V K₀ _).trans
          (sum_Ioc_vaughanTypeIICoeff_sq_le V K₀)).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog_K₀.1 hlog_K₀.2 3) (Nat.cast_nonneg _))
      have hR₀K : (R₀ : ℝ) ≤ K_max := (Nat.cast_le.mpr (min_le_left _ _)).trans hUV.1
      have hK₀K : (K₀ : ℝ) ≤ K_max := (Nat.cast_le.mpr
        (Nat.div_le_div_left (Nat.succ_le_succ (le_max_left _ _)) (Nat.succ_pos U))).trans hUV.2
      have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
      have hD_le : (R₀ : ℝ) * K₀ *
          (R₀ + 8 * ((K₀ : ℝ) / q + 1) * (R₀ + q * (Real.log q + 1))) ≤ 82 * E ^ 2 * L := by
        have h2 := pow_le_pow_left₀ (by positivity) hR₀K₀ 2
        have hK_nn : 0 ≤ K_max := hR₀K.trans' (Nat.cast_nonneg _)
        calc (R₀ : ℝ) * K₀ * (R₀ + 8 * ((K₀ : ℝ) / q + 1) * (R₀ + q * (Real.log q + 1)))
            = 9 * ((R₀ : ℝ) * K₀) * R₀ + 8 * ((R₀ : ℝ) * K₀) ^ 2 / q +
                8 * ((R₀ : ℝ) * K₀) * (K₀ + q) * (Real.log q + 1) := by
              field_simp [hq_pos.ne']
              ring
          _ ≤ 9 * (2 * (N : ℝ)) * K_max + 8 * (2 * (N : ℝ)) ^ 2 / q +
                8 * (2 * (N : ℝ)) * (K_max + q) * L := by gcongr
          _ = 18 * ((N : ℝ) * K_max) + 32 * ((N : ℝ) ^ 2 / q) +
                (16 * ((N : ℝ) * K_max) + 16 * ((N : ℝ) * q)) * L := by ring
          _ ≤ 82 * E ^ 2 * L := by nlinarith [hE_terms.1, hE_terms.2.1, hE_terms.2.2,
              le_mul_of_one_le_right (sq_nonneg E) hL1, hL1]
      have hMul : (A_sq * R₀) * (K₀ * L ^ 3) * (R₀ + 8 * ((K₀ : ℝ) / q + 1) *
          (R₀ + q * (Real.log q + 1))) ≤ 82 * A_sq * (E * L ^ 2) ^ 2 :=
        ((mul_le_mul_of_nonneg_left hD_le (by positivity : 0 ≤ A_sq * L ^ 3)).trans_eq'
          (by ring)).trans_eq (by ring)
      refine ((norm_bilinear_typeII_fourierChar_le L₀ R₀ V N q hq hcop hα _ _).trans
        (Real.sqrt_le_sqrt ((mul_le_mul (mul_le_mul hα_sq hβ_sq (by positivity)
          (by positivity)) le_rfl (by positivity) (by positivity)).trans hMul))).trans_eq ?_
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), mul_assoc]
  have hcard : ((Icc (Nat.log 2 (U + 1)) (Nat.log 2 (N / (V + 1)))).card : ℝ) ≤ 2 * L :=
    card_Icc_le_two_log (Nat.log_mono_right (Nat.div_le_self N (V + 1)))
  exact ((Finset.sum_le_sum hterm).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])).trans
    ((mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq (by ring))

private theorem sum_Ioc_divisor_card_minInvDist_div_le (M N q : ℕ) (hMN : M ≤ N) (hq : 1 ≤ q)
    (hqN : q ≤ N) {a : ℤ} (hcop : Int.gcd a q = 1) {α : ℝ}
    (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) :
    ∑ m ∈ Ioc 0 M, (m.divisors.card : ℝ) * minInvDist ((N : ℝ) / m) (α * m) ≤
      24 * ((N : ℝ) / Real.sqrt q + Real.sqrt (N * M) + Real.sqrt (N * q)) *
        (Real.log N + 1) ^ 3 := by
  let E : ℝ := (N : ℝ) / Real.sqrt q + Real.sqrt (N * M) + Real.sqrt (N * q)
  let L : ℝ := Real.log N + 1
  have hL1 : 1 ≤ L := by linarith [Real.log_natCast_nonneg N]
  rcases eq_or_ne M 0 with rfl | hM0
  · rw [Finset.Ioc_self, Finset.sum_empty]; positivity
  · have hE_tri := rpow_le_E_sq_triple N q (Nat.cast_nonneg M) (rfl : E = _)
    have hlogM := log_cast_add_one_le (max_le hMN hqN)
    rw [Nat.cast_max] at hlogM
    have hsum_div : (N : ℝ) * ∑ m ∈ Ioc 0 M, minInvDist ((N : ℝ) / m) (α * m) ≤
        30 * E ^ 2 * L :=
      ((mul_le_mul_of_nonneg_left (sum_Ioc_minInvDist_div_le M (Nat.cast_nonneg N) hq hcop hα)
        (Nat.cast_nonneg N)).trans_eq (by ring : _ = 10 * ((N : ℝ) ^ 2 / q + (N : ℝ) * M +
          (N : ℝ) * q) * (Real.log (max (M : ℝ) q) + 1))).trans (mul_le_mul
        (by linarith [hE_tri.1, hE_tri.2.1, hE_tri.2.2]) hlogM.2 hlogM.1 (by positivity))
    have hblock : ∀ j ∈ Icc (Nat.log 2 1) (Nat.log 2 M),
        ∑ m ∈ dyadicBlock 0 M j, (m.divisors.card : ℝ) * minInvDist ((N : ℝ) / m) (α * m) ≤
          12 * E * L ^ 2 := by
      intro j _
      set P := 2 ^ j
      have hP_posR : (0 : ℝ) < P := Nat.cast_pos.mpr Nat.one_le_two_pow
      set K := min M (2 * P - 1)
      have hlogK := log_cast_add_one_le (k := K) ((min_le_left _ _).trans hMN)
      have hd_sq : ∑ m ∈ dyadicBlock 0 M j, (m.divisors.card : ℝ) ^ 2 ≤ 2 * P * L ^ 3 :=
        (Finset.sum_le_sum_of_subset_of_nonneg (by
          rw [dyadicBlock_def]
          exact Finset.Ioc_subset_Ioc (Nat.zero_le _) (by omega)) fun _ _ _ => sq_nonneg _).trans
          ((sum_Ioc_divisor_card_sq_le K).trans (mul_le_mul
            (by exact_mod_cast (min_le_right M (2 * P - 1)).trans (by omega) : (K : ℝ) ≤ 2 * P)
            (pow_le_pow_left₀ hlogK.1 hlogK.2 3) (pow_nonneg hlogK.1 3) (by positivity)))
      have hmin_sq2 : (P : ℝ) * ∑ m ∈ dyadicBlock 0 M j,
          (minInvDist ((N : ℝ) / m) (α * m)) ^ 2 ≤ 30 * E ^ 2 * L :=
        ((mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun m hm => by
            rw [sq]
            exact mul_le_mul_of_nonneg_right ((minInvDist_le _ _).trans
              (div_le_div_of_nonneg_left (Nat.cast_nonneg N) hP_posR
                (by exact_mod_cast (mem_dyadicBlock_iff.mp hm).2.1)))
              (minInvDist_nonneg (by positivity) _)).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (fun _ hm => (mem_dyadicBlock_iff.mp hm).1)
              fun m _ _ => mul_nonneg (div_nonneg (Nat.cast_nonneg N) hP_posR.le)
                (minInvDist_nonneg (div_nonneg (Nat.cast_nonneg N) (Nat.cast_nonneg m))
                  (α * m))))
          hP_posR.le).trans_eq (by
            rw [← Finset.mul_sum, ← mul_assoc, mul_div_cancel₀ _ hP_posR.ne'])).trans hsum_div
      refine le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0) (by positivity)
        ((mul_le_mul_iff_right₀ hP_posR).mp (((mul_le_mul_of_nonneg_left
          (Finset.sum_mul_sq_le_sq_mul_sq _ _ _) hP_posR.le).trans_eq (by ring)).trans
          ((mul_le_mul hd_sq hmin_sq2 (by positivity) (by positivity)).trans
            (((mul_le_mul_of_nonneg_right (by norm_num : (60 : ℝ) ≤ 144)
              (by positivity : 0 ≤ (P : ℝ) * E ^ 2 * L ^ 4)).trans_eq (by ring)).trans_eq'
              (by ring)))))
    have hcard : ((Icc (Nat.log 2 1) (Nat.log 2 M)).card : ℝ) ≤ 2 * L :=
      card_Icc_le_two_log (Nat.log_mono_right hMN)
    rw [sum_Ioc_eq_sum_dyadic 0 M]
    exact (((Finset.sum_le_sum hblock).trans_eq (by
      rw [Finset.sum_const, nsmul_eq_mul])).trans
      (mul_le_mul_of_nonneg_right hcard (by positivity))).trans_eq (by ring)

/-- Foundational step toward `#17963`: minor-arc Vaughan–Vinogradov exponential sum bound for
the von Mangoldt function with `U = V = ⌊N ^ (2 / 5)⌋` (after [Vaughan1977]; [Davenport2000];
[IwaniecKowalski2004]; [Vaughan1997]; explicit finite-cutoff constant `80`, not a verbatim
constant from the cited texts). -/
theorem norm_sum_vonMangoldt_fourierChar_le {N q : ℕ} (hN : 1 ≤ N) (hq : 1 ≤ q)
    {a : ℤ} (hcop : Int.gcd a q = 1) {α : ℝ} (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) :
    ‖∑ n ∈ Ioc 0 N, (Λ n : ℂ) * (Real.fourierChar (α * n) : ℂ)‖ ≤
      80 * ((N : ℝ) / Real.sqrt q + (N : ℝ) ^ ((4 : ℝ) / 5) + Real.sqrt (N * q)) *
        (Real.log N + 1) ^ 4 := by
  have hlog4 : Real.log 4 + 4 < (27 : ℝ) / 5 := by linarith [Real.log_two_lt_d9, Real.log_four_eq]
  refine norm_fourierChar_of_cutoff_regime hN (deg := 4) (C := (27 : ℝ) / 5) (c0 := 80)
    (θ := (4 : ℝ) / 5) (by norm_num) (by norm_num) (by
      simpa only [Complex.real_smul, min_self] using (norm_vaughan_head_le (f := fun n =>
        (Real.fourierChar (α * n) : ℂ)) N N fun _ _ => (Circle.norm_coe _).le).trans
        (mul_le_mul_of_nonneg_right hlog4.le (Nat.cast_nonneg _))) fun hq_le_N hL1 => ?_
  let E : ℝ := (N : ℝ) / Real.sqrt q + (N : ℝ) ^ ((4 : ℝ) / 5) + Real.sqrt (N * q)
  let L : ℝ := Real.log N + 1
  obtain ⟨hU_le, hU_sq, hNU, hsqrtE⟩ := vaughan_cutoff_bounds hN
    (α := (2 : ℝ) / 5) (β := 3 / 5) (τ := 4 / 5) (θ := 4 / 5) (by norm_num) (by norm_num)
    (by norm_num)
  set U := Nat.floor ((N : ℝ) ^ ((2 : ℝ) / 5))
  have hEq : (q : ℝ) ≤ Real.sqrt (N * q) := Real.le_sqrt_of_sq_le
    ((sq (q : ℝ)).symm ▸ (by exact_mod_cast Nat.mul_le_mul_right q hq_le_N))
  have hEN : (N : ℝ) / q ≤ (N : ℝ) / Real.sqrt q := div_le_div_of_nonneg_left (Nat.cast_nonneg _)
    (by positivity) (Real.sqrt_le_iff.mpr ⟨by positivity,
      (sq (q : ℝ)).symm ▸ (by exact_mod_cast Nat.le_mul_of_pos_left q hq)⟩)
  have hdy := norm_sum_dyadic_vaughan_typeII_fourierChar_le N U U q hq hq_le_N hcop hα
    (c := Λ) (A_sq := (Real.log 4 + 4) * L) (K_max := (N : ℝ) ^ ((3 : ℝ) / 5))
    (by positivity) ⟨hNU, hNU⟩ fun R hR => by
      rcases eq_or_ne R 0 with rfl | hR0
      · simp
      · have hlogR := (log_cast_add_one_le (hR.trans (Nat.div_le_self N _))).2
        exact (sum_Ioc_vonMangoldt_sq_le (Nat.one_le_iff_ne_zero.mpr hR0)).trans
          ((mul_le_mul_of_nonneg_left (show Real.log R ≤ L by linarith) (by positivity)).trans_eq
            (by ring))
  have hsqrt_c : Real.sqrt (82 * ((Real.log 4 + 4) * L)) ≤ 22 * L :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [hlog4, hL1]⟩
  have htII : _ ≤ 44 * E * L ^ 4 := ((hsqrtE ▸ hdy).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt_c zero_le_two) (by positivity))
    (by positivity))).trans_eq (by ring)
  have hB1 : ∀ d t : ℕ, t ≤ N / d → ‖∑ k ∈ Ioc 0 t,
      (Real.fourierChar (α * ((d * k : ℕ) : ℝ)) : ℂ)‖ ≤ minInvDist ((N / d : ℕ) : ℝ) (α * d) :=
    fun d t ht => (congrArg norm (Finset.sum_congr rfl fun k _ =>
      congrArg (fun x => (Real.fourierChar x : ℂ)) (by rw [Nat.cast_mul, mul_assoc]))).trans_le
      ((norm_sum_Ioc_fourierChar_le_minInvDist 0 t (α * d)).trans (minInvDist_mono_left
        (Nat.cast_le.mpr ((Nat.sub_le t 0).trans ht)) _))
  have hmain := norm_sum_vonMangoldt_le_of_typeI_typeII N U U
    (fun n => (Real.fourierChar (α * n) : ℂ)) (B₁ := fun d => minInvDist ((N / d : ℕ) : ℝ) (α * d))
    (fun _ _ => (Circle.norm_coe _).le) (fun m _ => hB1 m (N / m) le_rfl)
    (fun d _ t ht => hB1 d t (Finset.mem_Ioc.mp ht).2) (fun _ _ => le_rfl)
  simp_rw [Complex.real_smul, Nat.cast_mul] at hmain
  have htI_le : ∀ M ≤ U * U, Real.log N *
      ∑ m ∈ Ioc 0 (min N M), minInvDist ((N / m : ℕ) : ℝ) (α * m) ≤ 10 * E * L ^ 4 := fun M hM => by
    have hlog := log_cast_add_one_le (max_le (min_le_left N M) hq_le_N)
    rw [Nat.cast_max] at hlog
    have hsum := ((Finset.sum_le_sum fun m _ => minInvDist_mono_left Nat.cast_div_le _).trans
      (sum_Ioc_minInvDist_div_le (min N M) (Nat.cast_nonneg _) hq hcop hα)).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hEN
        ((Nat.cast_le.mpr (min_le_right N M)).trans ((Nat.cast_le.mpr hM).trans hU_sq))) hEq)
        (by norm_num)) hlog.2 hlog.1 (by positivity))
    exact (((mul_le_mul (show Real.log N ≤ L by linarith) hsum (Finset.sum_nonneg fun _ _ =>
      minInvDist_nonneg (Nat.cast_nonneg _) _) (zero_le_one.trans hL1)).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 (by norm_num : 2 ≤ 4)) (by positivity)))
  change _ ≤ 80 * E * L ^ 4
  linarith [hmain, (mul_le_mul hlog4.le (cast_U_le_E hN (show (2 : ℝ) / 5 ≤ 4 / 5 by norm_num)
      hU_le : (U : ℝ) ≤ E) (Nat.cast_nonneg _) (by positivity)).trans (le_mul_of_one_le_right
      (by positivity) (one_le_pow₀ hL1 : 1 ≤ L ^ 4)), htI_le (U * U) le_rfl,
    htI_le U (Nat.le_mul_self U), htII, (by positivity : 0 ≤ E * L ^ 4)]

end Cslib.NumberTheory.VaughanIdentity
