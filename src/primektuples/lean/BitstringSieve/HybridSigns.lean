import BitstringSieve.ThreeOrMore
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
HYBRID_SIGNS.md. Coefficients and limit transfers. The integral
formulas, prime distribution estimates and the growth of the
unsigned simplex integrals are not formalized here.
-/
open Finset Filter Real
open scoped Topology
namespace BitstringSieve.HybridSigns
noncomputable section

/-- Slot m = 0 excludes primes. Slot m ≥ 1 uses 2m+1 prime factors. -/
def coeff (m : ℕ) : ℝ :=
  (if m = 0 then 1 else 0) - (-1)^m * π^(2*m) / (Nat.factorial (2*m+1) : ℝ)

theorem zero : coeff 0 = 0 := by simp [coeff]

theorem formula (m : ℕ) (hm : 0 < m) :
    coeff m = (-1 : ℝ)^(m+1)*π^(2*m) / (Nat.factorial (2*m+1) : ℝ) := by
  rw [coeff, if_neg hm.ne', pow_succ]
  ring

theorem coefficients : HasSum coeff 1 := by
  have ha : HasSum (fun m : ℕ => if m = 0 then (1:ℝ) else 0) 1 :=
    hasSum_ite_eq 0 1
  have hb := (Real.hasSum_sin π).div_const π
  rw [Real.sin_pi, zero_div] at hb
  have ht := ha.sub hb
  rw [sub_zero] at ht
  convert ht using 1
  funext m
  simp only [coeff, Pi.sub_apply, pow_succ]
  rw [div_right_comm, ← mul_assoc, mul_div_cancel_right₀ _ Real.pi_ne_zero]

/-- At fixed cutoff, the missing signed mass has the complementary limit. -/
theorem signed_tail {F : ℕ → ℝ} {a : ℕ → ℕ → ℝ}
    (ht : Tendsto F atTop (𝓝 2))
    (ha : ∀ m, Tendsto (fun X => a X m) atTop (𝓝 (2*coeff m))) (N : ℕ) :
    Tendsto (fun X => F X - ∑ m ∈ range N, a X m)
      atTop (𝓝 (2 - ∑ m ∈ range N, 2*coeff m)) :=
  ht.sub (tendsto_finset_sum _ (fun m _ => ha m))

theorem tail_limit :
    Tendsto (fun N => 2 - ∑ m ∈ range N, 2*coeff m) atTop (𝓝 0) := by
  have h := (coefficients.mul_left 2).tendsto_sum_nat
  simpa using (tendsto_const_nhds (x := (2:ℝ))).sub h

/-- Divergence follows even if only one factor count at a time
admits a lower comparison, with no uniform convergence in the count. -/
theorem unsigned {a : ℕ → ℕ → ℝ} {F c : ℕ → ℝ}
    (h : ∀ m, ∀ᶠ X in atTop, a X m ≤ F X)
    (ha : ∀ m, Tendsto (fun X => a X m) atTop (𝓝 (c m)))
    (hc : ∀ y : ℝ, ∃ m, y < c m) : Tendsto F atTop atTop := by
  refine tendsto_atTop.2 fun y => ?_
  obtain ⟨m, hm⟩ := hc y
  filter_upwards [h m, (ha m).eventually (lt_mem_nhds hm)] with X hx hX
  exact le_trans (le_of_lt hX) hx

theorem sine_kernel {t a : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ a) :
    0 ≤ 1/(1+(t-a)^2) - 1/(1+(t+a)^2) := by
  exact sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity)
    (by nlinarith [mul_nonneg ht ha]))

theorem log_kernel {t a : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ a) :
    0 ≤ Real.log ((1+(t+a)^2)/(1+(t-a)^2)) := by
  apply Real.log_nonneg
  exact (one_le_div (by positivity : 0 < 1+(t-a)^2)).mpr (by nlinarith [mul_nonneg ht ha])

end
end BitstringSieve.HybridSigns
