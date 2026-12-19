import TupleTransfer.ShiftLimits

/-!
# An explicit cutoff for the common family of calibration tests

Write L = log x and t = L^(1/20). At every z through the cube root
of log L, even (2 primorial(z))^z is at most t for large x.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Explicit
noncomputable section

def cutoff (x : ℕ) := ⌊(log (log x)) ^ (1/3:ℝ)⌋₊
def budget (x : ℕ) := exp (log (log x) / 20)

theorem log_grows : Tendsto (fun x : ℕ => log x) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem double_grows : Tendsto (fun x : ℕ => log (log x)) atTop atTop :=
  tendsto_log_atTop.comp log_grows

theorem cutoff_grows : Tendsto cutoff atTop atTop :=
  tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop
    (by norm_num : (0:ℝ) < 1/3)).comp double_grows)

theorem cutoff_mono {x y : ℕ} (h : 1 < log x) (hxy : x ≤ y) :
    cutoff x ≤ cutoff y := by
  apply Nat.floor_mono
  apply Real.rpow_le_rpow (log_pos h).le _ (by norm_num)
  exact log_le_log (by linarith) (log_le_log (by
    by_contra! h'
    have hz : (x:ℝ) = 0 := le_antisymm h' (by positivity)
    norm_num [hz] at h) (by exact_mod_cast hxy))

theorem budget_grows : Tendsto budget atTop atTop :=
  tendsto_exp_atTop.comp (double_grows.atTop_div_const (by norm_num : (0:ℝ) < 20))

structure Room (x z : ℕ) (t : ℝ) : Prop where
  big : 100 ≤ t
  logs : log x = t^20
  small : log (log x) ≤ t
  pos : 1 ≤ z
  prod : (2*(primorial z:ℝ))^z ≤ t
  length : log x ^ (z+4) < x

variable {x z : ℕ} {t : ℝ}

theorem Room.tp (R : Room x z t) : 0 < t := by linarith [R.big]
theorem Room.to_one (R : Room x z t) : 1 ≤ t := by linarith [R.big]
theorem Room.lp (R : Room x z t) : 1 < log x := by
  rw [R.logs]
  exact one_lt_pow₀ (by linarith [R.big]) (by decide)
theorem Room.xp (R : Room x z t) : (0:ℝ) < x := by
  have := R.lp
  by_contra! h
  have he := le_antisymm h (Nat.cast_nonneg x)
  norm_num [he] at this

theorem Room.q_le (R : Room x z t) : (primorial z:ℝ) ≤ t := by
  have hq : (1:ℝ) ≤ primorial z := by exact_mod_cast primorial_pos z
  exact le_trans (by linarith : (primorial z:ℝ) ≤ 2*primorial z)
    ((le_self_pow₀ (by linarith) (by have := R.pos; omega : z ≠ 0)).trans R.prod)

theorem Room.b_le (R : Room x z t) : (z:ℝ)+1 ≤ t := by
  have hb : (z:ℝ)+1 ≤ 2^z := by exact_mod_cast Nat.lt_two_pow_self (n := z)
  have hq : (1:ℝ) ≤ primorial z := by exact_mod_cast primorial_pos z
  exact hb.trans ((pow_le_pow_left₀ (by norm_num) (by linarith) z).trans R.prod)

theorem Room.t_le_log (R : Room x z t) : t ≤ log x := by
  rw [R.logs]
  exact le_self_pow₀ R.to_one (by decide)

theorem Room.xlarge (R : Room x z t) : log x ^ 3 ≤ x :=
  (pow_le_pow_right₀ R.lp.le (by omega : 3 ≤ z+4)).trans R.length.le

private theorem product_bound (hz : 1 ≤ z) :
    (2*(primorial z:ℝ))^z ≤ exp (7*(z:ℝ)^2) := by
  have hp : (primorial z:ℝ) ≤ 4^z := by exact_mod_cast primorial_le_four_pow z
  have h2 : (2:ℝ) ≤ 2^z := le_self_pow₀ (by norm_num) (by omega)
  calc
    _ ≤ ((2:ℝ)^z * 4^z)^z := by gcongr
    _ = exp ((z:ℝ)^2 * log 8) := by
      rw [← mul_pow,show (2:ℝ)*4=8 by norm_num,← pow_mul,
        ← exp_log (by positivity : 0 < (8:ℝ)^(z*z)),log_pow,Nat.cast_mul,sq]
    _ ≤ _ := exp_le_exp.mpr (by
      linarith only [mul_le_mul_of_nonneg_left
        (log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 8)) (sq_nonneg (z:ℝ))])

private theorem cube {x : ℕ} (hx : 1 < log x) :
    (cutoff x:ℝ)^3 ≤ log (log x) := by
  have hp := (log_pos hx).le
  refine (pow_le_pow_left₀ (by positivity) (Nat.floor_le
    (rpow_nonneg hp (1/3:ℝ))) 3).trans_eq ?_
  rw [← Real.rpow_mul_natCast hp]
  norm_num

theorem rooms : ∀ᶠ x in atTop, ∀ z ∈ Icc 1 (cutoff x), Room x z (budget x) := by
  have ht := (tendsto_exp_mul_div_rpow_atTop 1 (1/20) (by norm_num)).comp double_grows
  filter_upwards [budget_grows.eventually_ge_atTop 100,log_grows.eventually_gt_atTop 1,
    cutoff_grows.eventually_ge_atTop 140,ht.eventually_ge_atTop 1,
    eventually_gt_atTop 0] with x hb hl hd hu hx
  have ht' : 0 < budget x := exp_pos _
  have hx' : (0:ℝ) < x := by exact_mod_cast hx
  have he : log x = budget x ^ 20 := by
    unfold budget
    rw [← exp_nat_mul,show (↑(20:ℕ):ℝ)*(log (log x)/20)=log (log x) by push_cast; ring,
      exp_log (by linarith : 0 < log x)]
  have hs : log (log x) ≤ budget x := by
    simp only [Function.comp_apply,Real.rpow_one] at hu
    unfold budget
    rw [div_eq_inv_mul]
    simpa [one_div] using (one_le_div (log_pos hl)).mp hu
  intro z hz
  obtain ⟨hz,hle⟩ := mem_Icc.mp hz
  have hf : (140:ℝ) ≤ cutoff x := by exact_mod_cast hd
  have hq : (2*(primorial z:ℝ))^z ≤ budget x := by
    apply (product_bound hz).trans
    apply exp_le_exp.mpr
    have hu : (z:ℝ)^2 ≤ (cutoff x:ℝ)^2 := by gcongr
    linarith only [hu,cube hl,mul_le_mul_of_nonneg_right hf (sq_nonneg (cutoff x:ℝ))]
  refine ⟨hb,he,hs,hz,hq,?_⟩
  have hz' : (z:ℝ) ≤ budget x := by
    have h1 : (z:ℝ) ≤ cutoff x := by exact_mod_cast hle
    exact h1.trans ((le_self_pow₀ (by linarith : 1 ≤ (cutoff x:ℝ)) (by decide : 3 ≠ 0)).trans
      ((cube hl).trans hs))
  rw [← log_lt_log_iff (by positivity) hx',log_pow]
  push_cast
  have hh : budget x ^ 3 ≤ budget x ^ 20 :=
    pow_le_pow_right₀ (by linarith) (by decide)
  have h1 := mul_le_mul (add_le_add_left hz' 4) hs (log_pos hl).le
    (by linarith : 0 ≤ budget x + 4)
  nlinarith only [h1,hh,he,mul_pos ht' (by nlinarith : 0 < budget x ^ 2 - budget x - 4)]

end
end TupleTransfer.Explicit
