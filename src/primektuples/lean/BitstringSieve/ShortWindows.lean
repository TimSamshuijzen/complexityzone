import BitstringSieve.Elimination

/-!
Translate the offsets instead of subtracting two prefix estimates.
This retains the length of the interval in the error, even far from zero.
-/
open Finset Real Filter
open scoped Topology
namespace BitstringSieve
namespace Depth
noncomputable section

def shift (H : Finset ℕ) (y : ℕ) := H.image (y + ·)

theorem shift_nu (H : Finset ℕ) (y : ℕ) {p : ℕ} (hp : 0 < p) :
    nu (shift H y) p = nu H p := by
  rw [← forbidden_card hp, ← forbidden_card hp]
  let S := H.image (fun h : ℕ => -(h : ZMod p))
  have he : (shift H y).image (fun h : ℕ => -(h : ZMod p)) =
      S.image (fun r => -(y : ZMod p) + r) := by
    unfold shift S
    rw [image_image, image_image]
    exact image_congr (fun h _ => by simp [neg_add, add_comm])
  rw [he, card_image_of_injective _ (fun _ _ h => add_left_cancel h)]

theorem shift_class (H : Finset ℕ) (n y L : ℕ) :
    intervalCount H n y L = classCount (shift H y) n 1 0 L := by
  rw [intervalCount, classCount_one, card_filter, card_filter, sum_Ico_eq_sum_range,
    Nat.add_sub_cancel_left]
  apply sum_congr rfl
  intro i _
  have he : Candidate (primorial (prm n)) H (y+i) ↔
      Candidate (primorial (prm n)) (shift H y) i := by
    simp [Candidate, shift, add_assoc, add_comm, add_left_comm]
  simp only [he]

/-- Every interval, with the same constants at every starting point. -/
theorem interval_estimate {H : Finset ℕ} (ha : Admissible H) (n y L : ℕ) (hL : 1 ≤ L) :
    |(intervalCount H n y L : ℝ) - L * rho H (prm n)| ≤
      L * rho H (prm n) * (6 * (exponent H : ℝ) * scale n / (exponent H + log L)) ^ exponent H := by
  have had : Admissible (shift H y) := fun p hp => by rw [shift_nu H y hp.pos]; exact ha _ hp
  have he : exponent (shift H y) = exponent H := by
    unfold exponent shift
    rw [card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h)]
  have hr : rho (shift H y) (prm n) = rho H (prm n) := by
    rw [rho_eq_prod, rho_eq_prod]
    exact prod_congr rfl fun p hp => by rw [shift_nu H y (mem_filter.mp hp).2.pos]
  have hh := class_estimate had n 1 one_pos (by simp) 0 L (by simpa using hL)
  rw [← shift_class, Nat.cast_one, div_one, error, weight, rate, he, hr] at hh
  refine hh.trans_eq ?_
  rw [show 6 * (exponent H : ℝ) * scale n / (exponent H + log L) =
    6 * (exponent H : ℝ) / (exponent H + log L) * scale n by ring, mul_pow]
  ring

end
end Depth
open Depth

/-- Sieve depths with log p_m = o(log L) have relative error tending to zero.
    The position may vary arbitrarily, including along prime squares. -/
theorem early_interval_ratio {H : Finset ℕ} (ha : Admissible H) (m y L : ℕ → ℕ)
    (hlen : Tendsto L atTop atTop)
    (hearly : Tendsto (fun n => log (prm (m n)) / log (L n)) atTop (𝓝 0)) :
    Tendsto (fun n => (intervalCount H (m n) (y n) (L n) : ℝ) /
      (L n * rho H (prm (m n)))) atTop (𝓝 1) := by
  have hlog : Tendsto (fun n => log (L n)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hlen)
  have he : Tendsto (fun n => 18 * (exponent H : ℝ) *
      (1 / log (L n) + log (prm (m n)) / log (L n))) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds.div_atTop hlog (a := (1 : ℝ))).add hearly).const_mul
      (18 * (exponent H : ℝ))
  have ht := he.pow (exponent H)
  rw [zero_pow (exponent_pos _).ne'] at ht
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [hlen.eventually_gt_atTop 1] with n hn
  have hL : (1 : ℝ) < L n := by exact_mod_cast hn
  have hl := log_pos hL
  have hp := mul_pos (by linarith : 0 < (L n : ℝ)) (rho_pos ha (prm (m n)))
  rw [Real.norm_eq_abs, div_sub_one hp.ne', abs_div, abs_of_pos hp, div_le_iff₀ hp,
    mul_comm _ ((L n : ℝ) * rho H (prm (m n)))]
  apply (interval_estimate ha (m n) (y n) (L n) hn.le).trans
  apply mul_le_mul_of_nonneg_left _ hp.le
  apply pow_le_pow_left₀ (div_nonneg (mul_nonneg (by positivity) (scale_pos _).le) (by positivity))
  rw [← add_div, ← mul_div_assoc]
  have hsc := mul_le_mul_of_nonneg_left (scale_upper (m n))
    (Nat.cast_nonneg (α := ℝ) (exponent H))
  apply le_trans (div_le_div_of_nonneg_left
    (mul_nonneg (by positivity) (scale_pos _).le) hl (le_add_of_nonneg_left (Nat.cast_nonneg _)))
  exact div_le_div_of_nonneg_right (by linarith only [hsc]) hl.le

/-- The actual count in *each* square window is at most a constant times its mean. -/
theorem window_upper {H : Finset ℕ} (ha : Admissible H) (n : ℕ) :
    ((windowStarts H n).card : ℝ) ≤
      (1 + (18 * (exponent H : ℝ)) ^ exponent H) * expectedCount H n := by
  let L := prm (n+1)^2 - prm n^2
  let y := prm n^2 - width H
  have hsub : windowStarts H n ⊆
      (Ico y (y + L)).filter (Candidate (primorial (prm n)) H) := by
    intro a ha'
    obtain ⟨_, ⟨hl,hu⟩, hc⟩ := mem_windowStarts.mp ha'
    unfold y L
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, hc⟩
  have hL : prm n ≤ L := by
    unfold L
    have := Nat.pow_le_pow_left (show prm n + 1 ≤ prm (n+1) from prm_lt_succ n) 2
    have : prm n + prm n^2 ≤ prm (n+1)^2 := by nlinarith
    omega
  have he : expectedCount H n = (L : ℝ) * rho H (prm n) := by
    unfold expectedCount L
    rw [Nat.cast_sub (Nat.pow_le_pow_left (prm_lt_succ n).le 2)]
    push_cast
    rfl
  rw [he]
  refine (Nat.cast_le.mpr (show (windowStarts H n).card ≤ intervalCount H n y L from
    card_le_card hsub)).trans ?_
  have hi := (abs_le.mp (interval_estimate ha n y L ((prm_pos n).trans_le hL))).2
  have hr := scale_rate (exponent_pos H) n (Nat.cast_le.mpr hL)
  rw [rate, ← mul_pow, div_mul_eq_mul_div] at hr
  linarith only [hi, mul_le_mul_of_nonneg_left hr
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) L) (rho_nonneg H (prm n)))]

end BitstringSieve
