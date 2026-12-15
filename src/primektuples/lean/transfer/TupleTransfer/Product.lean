import TupleTransfer.Blocks
import TupleTransfer.Convergence
import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
# Mertens' product theorem for the bitstring density

Subtract the harmonic series on the exponential blocks. The difference
converges by the factorial bound. Its Abel limit is zero by the residue
of the zeta function at one. This identifies the constant without any
quantitative error term in the prime number theorem.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Mertens

noncomputable section

def coeff (k : ℕ) := block k - 1 / ((k:ℝ)+1)
def abel (r : ℝ) := (∑' k : ℕ, coeff k * r^k) * r

theorem coeff_sum (n : ℕ) :
    ∑ k ∈ range n, coeff k = mass (edge n) - harmonic n := by
  induction n with
  | zero =>
    have he : mass (edge 0) = 0 := by
      change ∑ p ∈ primes 0, weight p = 0
      simp [primes_zero]
    simp [he]
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,coeff,block,harmonic_succ]
    push_cast
    ring

theorem edge_ratio :
    Tendsto (fun n : ℕ => log (edge n) / n) atTop (𝓝 1) := by
  have ht := ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop (log 2)).const_sub 1
  rw [sub_zero] at ht
  have he : ∀ᶠ n : ℕ in atTop,
      1-log 2/(n:ℝ) ≤ log (edge n)/n ∧ log (edge n)/n ≤ 1 := by
    filter_upwards [eventually_gt_atTop 0,edge_grows.eventually (eventually_ge_atTop 1)]
      with n hn hm
    have hm' : (1:ℝ) ≤ edge n := by exact_mod_cast hm
    have hp : (0:ℝ) < edge n := by linarith
    have hh := log_le_log hp (Nat.floor_le (exp_pos (n:ℝ)).le)
    have hl := log_le_log (exp_pos (n:ℝ))
      (show exp n ≤ 2*(edge n:ℝ) by
        have h : exp n < (edge n:ℝ) + 1 := Nat.lt_floor_add_one _
        linarith)
    rw [log_exp] at hh
    rw [log_exp,log_mul (by norm_num) hp.ne'] at hl
    have hpos : (0:ℝ) < n := by positivity
    rw [div_le_one hpos,sub_le_iff_le_add,← add_div,le_div_iff₀ hpos]
    constructor <;> linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds
    (he.mono fun _ h => h.1) (he.mono fun _ h => h.2)

theorem coeff_limit {c : ℝ}
    (hc : Tendsto (fun n : ℕ => mass n - log (log n)) atTop (𝓝 c)) :
    Tendsto (fun n => ∑ k ∈ range n, coeff k) atTop (𝓝 (c-eulerMascheroniConstant)) := by
  have hr := edge_ratio.log one_ne_zero
  rw [log_one] at hr
  have ht := ((hc.comp edge_grows).add hr).sub tendsto_harmonic_sub_log
  rw [add_zero] at ht
  refine ht.congr' ?_
  filter_upwards [edge_grows.eventually (eventually_gt_atTop 1),eventually_gt_atTop 0]
    with n he hn
  simp only [Function.comp_apply,coeff_sum]
  rw [log_div (log_pos (by exact_mod_cast he : (1:ℝ) < edge n)).ne' (by positivity)]
  ring

theorem abel_bounds {d r : ℝ}
    (hd : Tendsto (fun n => ∑ k ∈ range n, coeff k) atTop (𝓝 d)) (hr : 0 < r) (hr' : r < 1) :
    r * pole r - (-log r)*allowance ≤ abel r - log (1-r) ∧
    abel r - log (1-r) ≤ pole r + (-log r)*allowance := by
  have ht := (pole_limit hr hr').comp
    (tendsto_atTop_mono (fun k => Nat.le_succ (edge k)) edge_grows)
  have hc := (summable_powerSeries_of_norm_lt_one hd.cauchySeq
    (show ‖r‖ < 1 by rw [Real.norm_eq_abs,abs_of_pos hr]; exact hr')).hasSum.mul_right r
  have hh := hasSum_pow_div_log_of_abs_lt_one (show |r| < 1 by rwa [abs_of_pos hr])
  have hb : Tendsto (fun n => ∑ k ∈ range n, block k * r^(k+1)) atTop
      (𝓝 (abel r - log (1-r))) := by
    rw [sub_eq_add_neg]
    refine (hc.add hh).tendsto_sum_nat.congr (fun n => ?_)
    apply sum_congr rfl
    intro k _
    simp only [Pi.add_apply,coeff,pow_succ]
    ring
  exact ⟨le_of_tendsto_of_tendsto' ((ht.const_mul r).sub_const _) hb
    (fun n => (block_bounds hr hr' n).1),
    le_of_tendsto_of_tendsto' hb (ht.add_const _) (fun n => (block_bounds hr hr' n).2)⟩

theorem abel_zero {d : ℝ}
    (hd : Tendsto (fun n => ∑ k ∈ range n, coeff k) atTop (𝓝 d)) :
    Tendsto abel (𝓝[<] 1) (𝓝 0) := by
  have hi : Tendsto (fun r : ℝ => r) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
  have hm : Tendsto (fun r : ℝ => 1-r) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using hi.const_sub 1,?_⟩
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact sub_pos.mpr (show r < (1:ℝ) from hr)
  have hx := (tendsto_log_mul_rpow_nhdsGT_zero (by norm_num : (0:ℝ) < 1)).comp hm
  simp only [Function.comp_def,Real.rpow_one] at hx
  have hz := left_log.neg.mul_const allowance
  have hl := ((hi.mul pole_normalized).add hx).sub hz
  have hu := pole_normalized.add hz
  simp only [neg_zero,zero_mul,mul_zero,add_zero,sub_zero] at hl hu
  have he : ∀ᶠ r : ℝ in 𝓝[<] 1, 0 < r ∧ r < 1 :=
    (eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds (by norm_num : (0:ℝ) < 1))).and
      self_mem_nhdsWithin
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [he] with r hr
    linarith only [(abel_bounds hd hr.1 hr.2).1]
  filter_upwards [he] with r hr
  linarith only [(abel_bounds hd hr.1 hr.2).2]

theorem mass_limit :
    Tendsto (fun n : ℕ => mass n - log (log n)) atTop (𝓝 eulerMascheroniConstant) := by
  obtain ⟨c,hc⟩ := mass_limit_exists
  have hd := coeff_limit hc
  have hi : Tendsto (fun r : ℝ => r) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
  have ha := (tendsto_tsum_powerSeries_nhdsWithin_lt hd).mul hi
  rw [mul_one] at ha
  have he : c - eulerMascheroniConstant = 0 := tendsto_nhds_unique ha (abel_zero hd)
  rwa [← sub_eq_zero.mp he]

/-- Mertens' third theorem in the notation of the sieve. -/
theorem product_limit :
    Tendsto (fun n : ℕ => rho {0} n * log n) atTop (𝓝 (exp (-eulerMascheroniConstant))) := by
  refine (Real.continuous_exp.continuousAt.tendsto.comp mass_limit.neg).congr' ?_
  filter_upwards [eventually_gt_atTop 1] with n hn
  have hp := rho_pos (H := {0}) (by intro p hp; rw [nu_singleton]; exact hp.one_lt) n
  simp only [Function.comp_apply,Pi.neg_apply]
  rw [mass_eq,neg_sub,sub_neg_eq_add,exp_add,exp_log (log_pos (by exact_mod_cast hn : (1:ℝ) < n)),
    exp_log hp,mul_comm]

end
end TupleTransfer.Mertens
