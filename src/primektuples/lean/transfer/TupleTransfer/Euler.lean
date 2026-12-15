import TupleTransfer.Factorial
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# Comparing damped prime weights to the Euler product

For 0 < r < 1 let s = -log r. Replacing the weight at p by
p^(-s) times the weight changes the corresponding logarithmic Euler
factor at 1+s by at most s log(p)/(p(p-1)).
-/

open Filter Topology Finset Real

namespace TupleTransfer.Mertens

noncomputable section

def damp (r : ℝ) (p : ℕ) := exp (log p * log r)
def term (r : ℝ) (p : ℕ) := -log (1 - damp r p / p)
def pole (r : ℝ) := log ‖riemannZeta (↑(1-log r : ℝ))‖

variable {p : ℕ} {r : ℝ}

theorem damp_le (hr : 0 < r) (hr' : r < 1) (p : ℕ) : damp r p ≤ 1 :=
  exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (log_natCast_nonneg _)
    (log_neg hr hr').le)

theorem factor_positive (hr : 0 < r) (hr' : r < 1) (hp : p.Prime) :
    0 < 1 - damp r p / p := by
  have h := cast_prime hp
  exact sub_pos.mpr ((div_lt_one (by linarith : (0:ℝ) < p)).mpr
    ((damp_le hr hr' p).trans_lt h))

theorem term_nonneg (hr : 0 < r) (hr' : r < 1) (hp : p.Prime) : 0 ≤ term r p := by
  have hy : 0 < damp r p := exp_pos _
  exact neg_nonneg.mpr (log_nonpos (factor_positive hr hr' hp).le (sub_le_self _ (by positivity)))

theorem term_error (hr : 0 < r) (hr' : r < 1) (hp : p.Prime) :
    |weight p * damp r p - term r p| ≤ -log r * remainder p := by
  let y := damp r p
  have hy : 0 < y := exp_pos _
  have hy' : y ≤ 1 := damp_le hr hr' _
  have hp1 := cast_prime hp
  have hp0 : (0:ℝ) < p := by linarith
  have hd : (0:ℝ) < (p:ℝ)-1 := by linarith
  have hv : (0:ℝ) < (p:ℝ)-y := by linarith
  have hf : 0 < 1-1/(p:ℝ) := sub_pos.mpr ((div_lt_one hp0).mpr hp1)
  have hg : 0 < 1-y/(p:ℝ) := factor_positive hr hr' hp
  let u := (1-y/(p:ℝ))/(1-1/(p:ℝ))
  have hu : 0 < u := div_pos hg hf
  have he : weight p * damp r p - term r p = log u - (1-y)*weight p := by
    rw [show log u = _ from log_div hg.ne' hf.ne',weight,term]
    unfold y
    ring
  have hl : (1-y)/(p:ℝ) ≤ log u := by
    refine le_trans (b := (1-y)/((p:ℝ)-y))
      (div_le_div_of_nonneg_left (by linarith) hv (by linarith)) ?_
    refine le_trans (le_of_eq ?_) (one_sub_inv_le_log_of_pos hu)
    unfold u
    rw [inv_div]
    field_simp
  have hh : log u ≤ (1-y)/((p:ℝ)-1) := by
    refine (log_le_sub_one_of_pos hu).trans_eq ?_
    unfold u
    field_simp
  obtain ⟨hl',hu'⟩ := weight_bounds hp
  have hb : (1-y)/(p:ℝ) ≤ (1-y)*weight p ∧ (1-y)*weight p ≤ (1-y)/((p:ℝ)-1) := by
    simpa only [mul_one_div] using And.intro
      (mul_le_mul_of_nonneg_left hl' (sub_nonneg.mpr hy'))
      (mul_le_mul_of_nonneg_left hu' (sub_nonneg.mpr hy'))
  rw [he]
  refine le_trans (b := (1-y)/((p:ℝ)-1) - (1-y)/p) (by rw [abs_le]; constructor <;> linarith) ?_
  have hdamp : 1-y ≤ -log r * log p := by
    unfold y damp
    linarith [add_one_le_exp (log p * log r)]
  rw [remainder,← mul_div_assoc]
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right hdamp (by positivity))
  field_simp
  ring

theorem pole_limit (hr : 0 < r) (hr' : r < 1) :
    Tendsto (fun n : ℕ => ∑ p ∈ n.primesBelow, term r p) atTop (𝓝 (pole r)) := by
  have hs : 1 < (↑(1-log r : ℝ) : ℂ).re := by
    rw [Complex.ofReal_re]
    linarith [log_neg hr hr']
  have he (p : ℕ) (hp' : p.Prime) : (p:ℂ) ^ (-(↑(1-log r : ℝ) : ℂ)) = ↑(damp r p / (p:ℝ)) := by
    have hp0 : (0:ℝ) < p := by exact_mod_cast hp'.pos
    rw [← Complex.ofReal_natCast,← Complex.ofReal_neg,← Complex.ofReal_cpow hp0.le,
      Real.rpow_def_of_pos hp0,show log p * -(1-log r) = log p * log r - log p by ring,
      Real.exp_sub,Real.exp_log hp0]
    rfl
  have ht := (riemannZeta_eulerProduct hs).norm.log
    (norm_ne_zero_iff.mpr (riemannZeta_ne_zero_of_one_lt_re hs))
  refine ht.congr (fun n => ?_)
  rw [norm_prod,Real.log_prod]
  · apply sum_congr rfl
    intro p hp
    have hp' := (Nat.mem_primesBelow.mp hp).2
    rw [he p (Nat.mem_primesBelow.mp hp).2,← Complex.ofReal_one,← Complex.ofReal_sub,← Complex.ofReal_inv,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (factor_positive hr hr' hp')),Real.log_inv]
    rfl
  · intro p hp
    rw [he p (Nat.mem_primesBelow.mp hp).2,← Complex.ofReal_one,← Complex.ofReal_sub,← Complex.ofReal_inv,Complex.norm_real]
    exact norm_ne_zero_iff.mpr (inv_ne_zero (factor_positive hr hr' (Nat.mem_primesBelow.mp hp).2).ne')

theorem left_log : Tendsto log (𝓝[<] (1:ℝ)) (𝓝 0) := by
  simpa only [log_one] using (continuousAt_log one_ne_zero).continuousWithinAt
    (s := Set.Iio 1) |>.tendsto

theorem pole_normalized :
    Tendsto (fun r : ℝ => pole r + log (1-r)) (𝓝[<] 1) (𝓝 0) := by
  have he : ∀ᶠ r : ℝ in 𝓝[<] 1, 0 < r ∧ r < 1 :=
    (eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds (by norm_num : (0:ℝ) < 1))).and
      self_mem_nhdsWithin
  have h₁ : Tendsto (fun r : ℝ => (1-r)/(-log r)) (𝓝[<] 1) (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' nhdsWithin_le_nhds
      tendsto_const_nhds ?_ ?_
    · filter_upwards [he] with r hr
      have h := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos hr.1) hr.1.le
      rw [mul_sub,mul_one,mul_inv_cancel₀ hr.1.ne'] at h
      rw [le_div_iff₀ (neg_pos.mpr (log_neg hr.1 hr.2))]
      change r * _ ≤ _
      linarith
    filter_upwards [he] with r hr
    rw [div_le_one (neg_pos.mpr (log_neg hr.1 hr.2))]
    linarith [log_le_sub_one_of_pos hr.1]
  have h₂ : Tendsto (fun r : ℝ => (↑(1-log r : ℝ) : ℂ)) (𝓝[<] 1) (𝓝[≠] 1) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa only [sub_zero,Complex.ofReal_one,Function.comp_def] using
        Complex.continuous_ofReal.continuousAt.tendsto.comp
          ((tendsto_const_nhds (x := (1:ℝ))).sub left_log)
    filter_upwards [he] with r hr
    change (↑(1-log r : ℝ) : ℂ) ≠ 1
    rw [← Complex.ofReal_one,Ne,Complex.ofReal_inj]
    linarith [log_neg hr.1 hr.2]
  have ht := (h₁.mul (riemannZeta_residue_one.comp h₂).norm)
  rw [norm_one,mul_one] at ht
  have hl := ht.log one_ne_zero
  rw [log_one] at hl
  refine hl.congr' ?_
  filter_upwards [he] with r hr
  have hs := neg_pos.mpr (log_neg hr.1 hr.2)
  have hn := norm_ne_zero_iff.mpr (riemannZeta_ne_zero_of_one_lt_re
    (by rw [Complex.ofReal_re]; linarith : 1 < (↑(1-log r : ℝ) : ℂ).re))
  simp only [Function.comp_apply,Pi.mul_apply,norm_mul]
  rw [show (↑(1-log r : ℝ) : ℂ)-1 = ↑(-log r) by push_cast; ring,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hs,← mul_assoc,div_mul_cancel₀ _ hs.ne',log_mul
      (sub_pos.mpr hr.2).ne' hn,add_comm]
  rfl

end
end TupleTransfer.Mertens
