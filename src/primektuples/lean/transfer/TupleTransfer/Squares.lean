import TupleTransfer.Product
import BitstringSieve.Main

/-!
# Sampling at prime squares

The prime number theorem in Multisets gives consecutive prime ratio
one. The change in x/(log x)^k over one window can be estimated
uniformly, with no division by a lower bound for the relative gap.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer

noncomputable section

def square (n : ℕ) := prm n ^ 2
def model (k x : ℕ) := (x:ℝ) / log x ^ k
def scale (k x : ℕ) := log (x:ℝ) ^ k / x

theorem square_strict : StrictMono square :=
  fun _ _ h => Nat.pow_lt_pow_left (prm_strictMono h) (by decide)

theorem square_grows : Tendsto square atTop atTop := square_strict.tendsto_atTop

theorem square_upper (n : ℕ) : square (n+1) ≤ 4 * square n := by
  simpa only [square,mul_pow,show (2:ℕ)^2 = 4 by decide] using
    Nat.pow_le_pow_left (prm_succ_le_two_mul n) 2

theorem scale_zero (k : ℕ) : Tendsto (scale k) atTop (𝓝 0) := by
  simpa [scale,Function.comp_def] using
    (Real.tendsto_pow_log_div_mul_add_atTop 1 0 k one_ne_zero).comp tendsto_natCast_atTop_atTop

theorem prime_log_ratio :
    Tendsto (fun n => log (prm (n+1)) / log (prm n)) atTop (𝓝 1) := by
  have ht := ((Mertens.log_grows.comp prm_strictMono.tendsto_atTop).const_div_atTop
    (log 2)).add_const 1
  rw [zero_add] at ht
  have he : ∀ᶠ n in atTop, 1 ≤ log (prm (n+1)) / log (prm n) ∧
      log (prm (n+1)) / log (prm n) ≤ log 2 / log (prm n) + 1 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hp : (1:ℝ) < prm n := by exact_mod_cast (prm_prime hn).one_lt
    have h₁ := log_le_log (by linarith : (0:ℝ) < prm n) (Nat.cast_le.mpr (prm_lt_succ n).le)
    have h₂ := log_le_log (Nat.cast_pos.mpr (prm_pos (n+1)) : (0:ℝ) < _)
      (Nat.cast_le.mpr (prm_succ_le_two_mul n))
    rw [Nat.cast_mul,Nat.cast_ofNat,log_mul (by norm_num) (by linarith)] at h₂
    have hl := log_pos hp
    rw [le_div_iff₀ hl,one_mul,div_le_iff₀ hl,add_mul,div_mul_cancel₀ _ hl.ne',one_mul]
    exact ⟨h₁,h₂⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (he.mono fun _ h => h.1) (he.mono fun _ h => h.2)

theorem prime_ratio : Tendsto (fun n => (prm (n+1):ℝ) / prm n) atTop (𝓝 1) := by
  have hp : Tendsto (fun n : ℕ => (n:ℝ) * log (prm n) / prm n) atTop (𝓝 1) := by
    refine (Multisets.prime_count_limit.comp (tendsto_natCast_atTop_atTop.comp
      prm_strictMono.tendsto_atTop)).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have he : prm n = Multisets.rowPrime n := by cases n <;> rfl
    simp only [Function.comp_apply,he,Multisets.primesTo_row,Multisets.card_rowPrimes hn]
  have hr := ((hp.mul prime_log_ratio).div (hp.comp (tendsto_add_atTop_nat 1)) one_ne_zero).div
    (tendsto_natCast_div_add_atTop (1:ℝ)) one_ne_zero
  rw [one_mul,div_one,div_one] at hr
  refine hr.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h₁ : (1:ℝ) < prm n := by exact_mod_cast (prm_prime hn).one_lt
  have h₂ : (1:ℝ) < prm (n+1) := by exact_mod_cast (prm_succ_prime n).one_lt
  have h₃ := log_pos h₁
  have h₄ := log_pos h₂
  have h₅ : (0:ℝ) < prm n := by linarith
  have h₆ : (0:ℝ) < prm (n+1) := by linarith
  simp only [Function.comp_apply,Pi.div_apply,Pi.mul_apply,Nat.cast_add,Nat.cast_one]
  field_simp
  ring

theorem square_ratio : Tendsto (fun n => (square (n+1):ℝ) / square n) atTop (𝓝 1) := by
  simpa only [square,Nat.cast_pow,div_pow,one_pow] using prime_ratio.pow 2

theorem square_log_ratio :
    Tendsto (fun n => log (square (n+1)) / log (square n)) atTop (𝓝 1) := by
  refine prime_log_ratio.congr (fun n => ?_)
  simp only [square,Nat.cast_pow,Real.log_pow,Nat.cast_ofNat,
    mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]

private theorem model_change {x y : ℝ} (k : ℕ) (hx : 1 < x) (hxy : x < y) (hy : y ≤ 4*x) :
    1-4*k/log x ≤ (y/log y^k - x/log x^k)*log x^k/(y-x) ∧
    (y/log y^k - x/log x^k)*log x^k/(y-x) ≤ 1 := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hu := log_pos hx
  have hv := log_pos (hx.trans hxy)
  have hl := log_le_log hx0 hxy.le
  have hn := sub_pos.mpr hxy
  have hg := log_le_sub_one_of_pos (div_pos hy0 hx0)
  rw [log_div hy0.ne' hx0.ne'] at hg
  have he : log y - log x ≤ (y-x)/x := by
    rw [sub_div,div_self hx0.ne']
    linarith
  have hd : 1 - log x/log y ≤ ((y-x)/x)/log x := by
    rw [show 1-log x/log y = (log y-log x)/log y by field_simp]
    exact (div_le_div_of_nonneg_right he hv.le).trans
      (div_le_div_of_nonneg_left (by positivity) hu hl)
  have ht : 1 - (log x/log y)^k ≤ k * ((y-x)/x/log x) := by
    have h := one_add_mul_le_pow (show -2 ≤ log x/log y - 1 by
      have := div_pos hu hv
      linarith) k
    rw [add_sub_cancel] at h
    linarith [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg k)]
  have heq : (y/log y^k - x/log x^k)*log x^k = y*(log x/log y)^k - x := by
    rw [sub_mul,div_mul_cancel₀ _ (pow_pos hu k).ne',div_pow]
    ring
  rw [heq,le_div_iff₀ hn,div_le_one hn]
  constructor
  · have hb := (mul_le_mul_of_nonneg_left ht hy0.le).trans
      (mul_le_mul_of_nonneg_right hy (by positivity))
    rw [show 4*x*(k*((y-x)/x/log x)) = 4*k/log x*(y-x) by field_simp; ring] at hb
    linarith
  exact sub_le_sub_right (mul_le_of_le_one_right hy0.le
    (pow_le_one₀ (by positivity) ((div_le_one hv).mpr hl))) _

theorem model_slope (k : ℕ) :
    Tendsto (fun n => (model k (square (n+1)) - model k (square n)) * log (square n)^k /
      ((square (n+1):ℝ)-square n)) atTop (𝓝 1) := by
  have ht := ((Mertens.log_grows.comp square_grows).const_div_atTop (4*(k:ℝ))).const_sub 1
  rw [sub_zero] at ht
  have he := (square_grows.eventually (eventually_gt_atTop 1)).mono fun n hn =>
    model_change (x := (square n:ℝ)) (y := (square (n+1):ℝ)) k (by exact_mod_cast hn)
      (by exact_mod_cast square_strict (Nat.lt_succ_self n)) (by exact_mod_cast square_upper n)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds
    (he.mono fun _ h => h.1) (he.mono fun _ h => h.2)

end
end TupleTransfer
