import TupleTransfer.Factorial
import Multisets.PrimeProgressions

/-!
# Convergence of the sieve product on the logarithmic scale

Subtract the error in the weighted sum divided by log n. The corrected
sequence has increments bounded by a telescoping difference.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Mertens

noncomputable section

def err (n : ℕ) := weighted n - log n

def adjusted (n : ℕ) := mass n - log (log n) - err n / log n

theorem log_grows : Tendsto (fun n : ℕ => log n) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem prime_count :
    Tendsto (fun n : ℕ => ((n+1).primesBelow.card:ℝ) * log n / n) atTop (𝓝 1) := by
  simpa only [Function.comp_def,Multisets.primesTo,Nat.floor_natCast,Nat.primesBelow] using
    Multisets.prime_count_limit.comp (tendsto_natCast_atTop_atTop (R := ℝ))

theorem err_bound : ∀ᶠ n in atTop, |err n| ≤ 2 + allowance := by
  filter_upwards [eventually_gt_atTop 0,prime_count.eventually_lt_const
    (by norm_num : (1:ℝ) < 2)] with n hn h
  obtain ⟨hl,hu⟩ := weighted_bounds hn
  rw [err,abs_le]
  constructor <;> linarith

theorem weighted_step (n : ℕ) :
    weighted (n+1) = weighted n + log (n+1:ℕ) * (mass (n+1)-mass n) := by
  have hn : n+1 ∉ (n+1).primesBelow := by simp [Nat.mem_primesBelow]
  simp only [weighted,mass,Nat.primesBelow_succ (n+1)]
  split <;> simp [hn,add_comm]

private theorem log_error {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hu : y - x ≤ 1) :
    |(y-x)/y - (log y - log x)| ≤ 1/x - 1/y := by
  have hy := hx.trans_le hxy
  have hl := one_sub_inv_le_log_of_pos (div_pos hy hx)
  have hh := log_le_sub_one_of_pos (div_pos hy hx)
  rw [log_div hy.ne' hx.ne',inv_div] at hl
  rw [log_div hy.ne' hx.ne'] at hh
  have hp := sub_nonneg.mpr (one_div_le_one_div_of_le hx hxy)
  rw [abs_le]
  have he : (y-x)/y = 1 - x/y := by field_simp
  have he' : y/x - 1 - (y-x)/y = (y-x)*(1/x - 1/y) := by field_simp; ring
  constructor <;> linarith [mul_le_of_le_one_left hp hu]

theorem adjusted_step {n : ℕ} (hn : 1 < n) (hb : |err n| ≤ 2 + allowance) :
    |adjusted (n+1) - adjusted n| ≤
      (3+allowance) * (1/log n - 1/log (n+1:ℕ)) := by
  have hn' : (1:ℝ) < n := by exact_mod_cast hn
  have hx := log_pos hn'
  have hxy : log n ≤ log (n+1:ℕ) := log_le_log (by linarith) (by exact_mod_cast Nat.le_succ n)
  have hy := hx.trans_le hxy
  have hu : log (n+1:ℕ) - log n ≤ 1 := by
    rw [← log_div (by positivity) (by linarith)]
    refine (log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [sub_le_iff_le_add,div_le_iff₀ (by linarith)]
    push_cast
    linarith
  have he : adjusted (n+1) - adjusted n =
      ((log (n+1:ℕ)-log n)/log (n+1:ℕ) - (log (log (n+1:ℕ)) - log (log n))) +
      err n * (1/log n - 1/log (n+1:ℕ)) := by
    unfold adjusted err
    rw [weighted_step,sub_div,add_div,mul_div_cancel_left₀ _ hy.ne']
    ring
  rw [he]
  refine (abs_add_le _ _).trans ((add_le_add (log_error hx hxy hu) ?_).trans
    (show _ + (2+allowance)*(1/log n - 1/log (n+1:ℕ)) ≤ _ by ring_nf; exact le_rfl))
  have hp := sub_nonneg.mpr (one_div_le_one_div_of_le hx hxy)
  rw [abs_mul,abs_of_nonneg hp]
  exact mul_le_mul_of_nonneg_right hb hp

theorem adjusted_cauchy : CauchySeq adjusted := by
  apply Metric.cauchySeq_iff'.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.1 (err_bound.and (eventually_gt_atTop 1))
  obtain ⟨k,hk,hk'⟩ := ((eventually_ge_atTop N).and
    ((log_grows.const_div_atTop (3+allowance)).eventually_lt_const hε)).exists
  refine ⟨k,fun n hn => ?_⟩
  rw [Real.dist_eq]
  have h (m : ℕ) (hm : k ≤ m) :
      |adjusted m - adjusted k| ≤ (3+allowance)*(1/log k - 1/log m) := by
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ i hi ih =>
      have hb := hN i (hk.trans hi)
      refine (abs_sub_le _ (adjusted i) _).trans ?_
      linarith only [adjusted_step hb.2 hb.1,ih]
  refine (h n hn).trans_lt (lt_of_le_of_lt ?_ hk')
  rw [mul_sub,mul_one_div]
  exact sub_le_self _ (mul_nonneg (by linarith [allowance_nonneg])
    (div_nonneg zero_le_one (log_natCast_nonneg _)))

theorem mass_limit_exists :
    ∃ c : ℝ, Tendsto (fun n : ℕ => mass n - log (log n)) atTop (𝓝 c) := by
  obtain ⟨c,hc⟩ := cauchySeq_tendsto_of_complete adjusted_cauchy
  have he : Tendsto (fun n : ℕ => err n / log n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_
      (log_grows.const_div_atTop (2+allowance))
    filter_upwards [err_bound] with n hn
    rw [Function.comp_apply,abs_div,abs_of_nonneg (log_natCast_nonneg n)]
    exact div_le_div_of_nonneg_right hn (log_natCast_nonneg n)
  exact ⟨c,by simpa only [adjusted,sub_add_cancel,add_zero] using hc.add he⟩

end
end TupleTransfer.Mertens
