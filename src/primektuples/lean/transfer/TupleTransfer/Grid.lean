import TupleTransfer.Pairs
import Multisets.FixedResidues
import Multisets.PrimeProfile

/-!
# Reading the fixed-gap count from the multiset grid

Sparsity of twin ends makes each factor in the zero fraction tend
uniformly to one half. This measures the logarithm on the scale of the
actual number of twins, even if there were only finitely many.
-/

open Filter Topology Finset BitstringSieve
open scoped Classical

namespace TupleTransfer

theorem twin_partial_eq (n : ℕ) :
    Multisets.singularPartial n = 2 * twinPartial (n+2) := by
  induction n with
  | zero => simp [Multisets.singularPartial,twinPartial_of_le_two]
  | succ n ih =>
    rw [show n.succ + 2 = n+2+1 by omega,twinPartial_succ _ (by omega),← mul_assoc,← ih]
    simp only [Multisets.singularPartial,prod_range_succ,mul_assoc,Nat.cast_add,Nat.cast_ofNat]

theorem twin_constant_eq : Multisets.singularConstant = singularSeries {0,2} := by
  rw [singularSeries_twin]
  apply tendsto_nhds_unique Multisets.singular_limit
  exact ((twinPartial_tendsto.comp (tendsto_add_atTop_nat 2)).const_mul 2).congr
    (fun n => (twin_partial_eq n).symm)

open Multisets

/-- The last row whose prime is at most x+2. -/
noncomputable def gridRow (x : ℕ) := Nat.primeCounting (x+2)

theorem gridRow_grows : Tendsto gridRow atTop atTop :=
  Nat.tensto_primeCounting.comp (tendsto_add_atTop_nat 2)

theorem gridRow_prime {p : ℕ} (hp : p.Prime) (x : ℕ) :
    p ≤ rowPrime (gridRow x) ↔ p ≤ x+2 := by
  have hc : 0 < gridRow x :=
    Nat.pos_of_ne_zero (fun h => by have := Nat.primeCounting_eq_zero_iff.mp h; omega)
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
  rw [hk,rowPrime]
  change Nat.count Nat.Prime (x+2+1) = k+1 at hk
  constructor
  · intro h
    have := Nat.nth_lt_of_lt_count (p := Nat.Prime) (n := x+2+1) (k := k) (by omega)
    omega
  intro h
  apply (Nat.count_le_iff_le_nth Nat.infinite_setOf_prime).mp
  have hlt := Nat.count_strict_mono (p := Nat.Prime) hp (show p < x+2+1 by omega)
  rw [hk] at hlt
  exact Nat.le_of_lt_succ hlt

theorem grid_count (x : ℕ) :
    twinCount (rowPrime (gridRow x)) = tupleCount {0,2} x := by
  rw [twinCount,Nat.count_eq_card_filter_range,tupleCount]
  congr 1
  ext n
  simp [TwinStart]
  intro _ hq
  have := gridRow_prime hq x
  omega

private theorem grid_lower {r t : ℕ} (hr : 2 ≤ r) (ht : t ≤ r-1)
    (hl : 0 ≤ (1-1/(r:ℝ)-(t:ℝ)/r)/2) :
    ((1-1/(r:ℝ)-(t:ℝ)/r)/2)^t ≤ binomialRatio (r-1) t := by
  rw [binomialRatio_prod ht]
  have he (v : ℝ) : v^t = ∏ _i ∈ range t, v := by simp
  rw [he]
  refine Finset.prod_le_prod (fun _ _ => hl) ?_
  intro i hi
  rw [mem_range] at hi
  have hii : (i:ℝ) < t := by exact_mod_cast hi
  have ht' : (t:ℝ)+1 ≤ r := by exact_mod_cast (show t+1 ≤ r by omega)
  have hr' : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  rw [ratioFactor,Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one]
  calc
    _ = ((r:ℝ)-1-t)/(2*r) := by field_simp; ring_nf; simp
    _ ≤ _ := div_le_div₀ (by linarith) (by linarith) (by linarith)
      (by linarith [Nat.cast_nonneg (α := ℝ) i])

/-- The diagonal zero fraction costs log 2 per twin pair. -/
theorem grid_log_per_twin :
    Tendsto (fun x : ℕ => -Real.log (zeroFraction (gridRow x)) / (tupleCount {0,2} x:ℝ))
      atTop (𝓝 (Real.log 2)) := by
  have hs : Tendsto (fun x : ℕ => (tupleCount {0,2} x:ℝ) / gridRow x) atTop (𝓝 0) := by
    simpa only [Function.comp_def,grid_count] using
      (show Tendsto _ _ _ from sparseTwins).comp gridRow_grows
  have hr := ((tendsto_natCast_atTop_atTop (R := ℝ)).comp gridRow_grows).const_div_atTop 1
  have hl := (((tendsto_const_nhds (x := (1:ℝ))).sub hr).sub hs).div_const 2
  simp only [Function.comp_apply,sub_zero] at hl
  have hu := (hl.log (by norm_num)).neg
  rw [Real.log_div one_ne_zero (by norm_num),Real.log_one,zero_sub,neg_neg] at hu
  have he : ∀ᶠ x in atTop,
      Real.log 2 ≤ -Real.log (zeroFraction (gridRow x)) / (tupleCount {0,2} x:ℝ) ∧
      -Real.log (zeroFraction (gridRow x)) / (tupleCount {0,2} x:ℝ) ≤
        -Real.log ((1-1/(gridRow x:ℝ)-(tupleCount {0,2} x:ℝ)/gridRow x)/2) := by
    filter_upwards [gridRow_grows.eventually (eventually_ge_atTop 2),eventually_ge_atTop 3,
      hl.eventually_const_lt (by norm_num : (0:ℝ) < 1/2)] with x hx hx3 hp
    have ht : tupleCount {0,2} x ≤ gridRow x-1 := by
      rw [← grid_count]
      exact twinCount_le (by omega)
    have ht' : (0:ℝ) < tupleCount {0,2} x := by
      apply Nat.cast_pos.mpr
      exact card_pos.mpr ⟨3,mem_filter.mpr ⟨mem_range.mpr (by omega),by decide⟩⟩
    rw [zeroFraction_eq hx,grid_count]
    have h₁ := Real.log_le_log (binomialRatio_pos ht) (binomialRatio_le_half_pow ht)
    have h₂ := Real.log_le_log (pow_pos hp _) (grid_lower hx ht hp.le)
    rw [Real.log_pow,Real.log_div one_ne_zero (by norm_num),Real.log_one] at h₁
    rw [Real.log_pow] at h₂
    rw [le_div_iff₀ ht',div_le_iff₀ ht']
    constructor <;> linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (he.mono fun _ h => h.1) (he.mono fun _ h => h.2)

/-- The diagonal statistic at the scale of the Hardy–Littlewood prediction. -/
noncomputable def gridRate (x : ℕ) :=
  -Real.log (zeroFraction (gridRow x)) * Real.log x ^ 2 / x

theorem twins_iff_grid :
    HardyLittlewood {0,2} ↔ Tendsto gridRate atTop (𝓝 (singularConstant * Real.log 2)) := by
  rw [hardyLittlewood_iff_normalized twins_admissible,twin_constant_eq]
  have he : ∀ᶠ x in atTop, gridRate x =
      normalized {0,2} x * (-Real.log (zeroFraction (gridRow x)) / (tupleCount {0,2} x:ℝ)) := by
    filter_upwards [eventually_ge_atTop 3] with x hx
    have ht : (0:ℝ) < tupleCount {0,2} x := by
      apply Nat.cast_pos.mpr
      exact card_pos.mpr ⟨3,mem_filter.mpr ⟨mem_range.mpr (by omega),by decide⟩⟩
    rw [gridRate,normalized,show ({0,2}:Finset ℕ).card = 2 by decide]
    field_simp
    ring
  constructor
  · intro hn
    exact (hn.mul grid_log_per_twin).congr' (he.mono fun _ h => h.symm)
  intro hg
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have ht := hg.div grid_log_per_twin hl.ne'
  rw [mul_div_cancel_right₀ _ hl.ne'] at ht
  refine ht.congr' ?_
  filter_upwards [he,grid_log_per_twin.eventually_const_lt hl] with x hx hp
  rw [Pi.div_apply,hx,mul_div_cancel_right₀ _ hp.ne']

end TupleTransfer
