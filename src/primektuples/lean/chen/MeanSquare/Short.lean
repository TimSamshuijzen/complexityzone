import MeanSquare.Bands

/-! A short-interval version of the correlation inequality. -/

open Finset Filter Real
noncomputable section
namespace TupleTransfer.MeanSquare

variable {M x H J : ℕ}

lemma band_response (hm : 0 < M) (hj : 16*(J-1)*H ≤ M) {h : ℕ} (hh : h ≤ H) :
    (J:ℝ)/2 ≤ (∑ t ∈ range J, phase (-freq M t) h).re := by
  rw [Complex.re_sum]
  have hu : ∑ _t ∈ range J, (1/2:ℝ) = J/2 := by simp; ring
  rw [← hu]
  refine sum_le_sum fun t ht => ?_
  have h1 : t ≤ J-1 := by have := mem_range.mp ht; omega
  have h2 : (16:ℝ)*t*h ≤ M := by
    exact_mod_cast (show 16*t*h ≤ M from (show 16*t*h ≤ 16*(J-1)*H by gcongr).trans hj)
  have he : ‖phase (-freq M t) h - 1‖ ≤ 1/2 := by
    have hu := slow_phase (-(freq M t)*h) 0
    have hz (α : ℝ) : phase α 0 = 1 := by rw [phase,e_eq];exact ⟨0,by simp⟩
    rw [hz,show phase (-(freq M t)*h) (0+1) = phase (-freq M t) h by simp [phase]] at hu
    apply hu.trans
    unfold freq
    rw [abs_mul,abs_neg,abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
    field_simp
    linarith
  have hl := (Complex.abs_re_le_norm _).trans he
  rw [Complex.sub_re,Complex.one_re] at hl
  linarith [(abs_le.mp hl).1]

lemma band_lower (f g : ℕ → ℝ) (hx : 2*x < M) (hh : H ≤ x) (hj : 16*(J-1)*H ≤ M) :
    (J:ℝ)/2 * M * energy H (corr x f g) ≤
      (∑ j ∈ range M, ft (corr x f g) H (freq M j) *
        band J (centered M x f g) j).re := by
  let b := corr x f g
  let A := centered M x f g
  have hm : 0 < M := by omega
  have hw (j : ℕ) : ft b H (freq M j) =
      ∑ n ∈ Icc 1 H, (b n:ℂ)*phase (freq M j) n :=
    (sum_one (fun n => (b n:ℂ)*phase (freq M j) n) H).symm
  change (J:ℝ)/2 * M * energy H b ≤ (∑ j ∈ range M, ft b H (freq M j) * band J A j).re
  simp only [hw,sum_mul,energy,mul_sum]
  rw [sum_comm,Complex.re_sum]
  refine sum_le_sum fun h hi => ?_
  obtain ⟨hp,hu⟩ := mem_Icc.mp hi
  simp_rw [mul_assoc,← mul_sum]
  rw [band_invert hm (centered_period hm x f g),centered_invert f g hx hp (hu.trans hh)]
  have he := mul_le_mul_of_nonneg_right (band_response hm hj hu)
    (show 0 ≤ (M:ℝ)*b h ^ 2 by positivity)
  change _ ≤ ((b h:ℂ) * (_ * ((M:ℂ)*b h))).re
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.natCast_re,
    Complex.natCast_im]
  linarith only [he]

/-- Only the centered sums of J adjacent spectral values are needed.
In particular a constant spectrum costs nothing, regardless of its size. -/
theorem short_bessel (f g : ℕ → ℝ) (hx : 2*x < M) (hh : H ≤ x) (hj : 16*(J-1)*H ≤ M) :
    (J:ℝ)^2 * M * energy H (corr x f g) ≤
      4 * power M (band J (centered M x f g)) := by
  let b := corr x f g
  let B := band J (centered M x f g)
  have he : (J:ℝ)/2 * M * energy H b ≤ ∑ j ∈ range M, ‖ft b H (freq M j)‖ * ‖B j‖ := by
    refine ((band_lower f g hx hh hj).trans (Complex.re_le_norm _)).trans ?_
    exact (norm_sum_le _ _).trans_eq (sum_congr rfl fun _ _ => norm_mul _ _)
  have hb : 0 ≤ power M B := sum_nonneg fun _ _ => sq_nonneg _
  rcases (energy_nonneg H b).eq_or_lt with hz | hp
  · change (J:ℝ)^2*M*energy H b ≤ 4*power M B
    rw [← hz,mul_zero]
    positivity
  have hm : 0 < M := by omega
  have ht := (pow_le_pow_left₀ (by positivity) he 2).trans
    (sum_mul_sq_le_sq_mul_sq (range M) _ _)
  rw [parseval b (by omega)] at ht
  change _ ≤ (M:ℝ)*energy H b * power M B at ht
  change (J:ℝ)^2*M*energy H b ≤ 4*power M B
  apply (mul_le_mul_iff_right₀ (show 0 < (M:ℝ)*energy H b by positivity)).mp
  linarith only [ht]

lemma spectrum_upper (f g : ℕ → ℝ) (hx : 2*x < M) {B : ℝ} (hb : ∀ α, ‖ft g (2*x) α‖ ≤ B) :
    power M (spectrum M x f g) ≤ (M:ℝ)*B^2 * energy x f := by
  unfold power spectrum
  calc
    _ ≤ ∑ j ∈ range M, ‖ft f x (freq M j)‖^2 * B^2 := by
      refine sum_le_sum fun j _ => ?_
      rw [norm_mul,mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hb _) 2) (sq_nonneg _)
    _ = _ := by rw [← sum_mul,parseval f (by omega)];ring

/-- The diagonal and the differences inside each frequency band are
subtracted exactly, even when the final upper bound uses a supremum. -/
theorem cancellation_bound (f g : ℕ → ℝ) (hx : 2*x < M) {B : ℝ}
    (hb : ∀ α, ‖ft g (2*x) α‖ ≤ B) (J : ℕ) :
    power M (band J (centered M x f g)) +
        variation M J (spectrum M x f g) + (J:ℝ)^2*M*corr x f g 0 ^ 2 ≤
      (J:ℝ)^2 * M * B^2 * energy x f := by
  have ht := band_identity J (centered_period (by omega : 0 < M) x f g)
  have hd : variation M J (centered M x f g) = variation M J (spectrum M x f g) := by
    simp only [variation,centered,sub_sub_sub_cancel_right]
  rw [hd] at ht
  rw [ht]
  linarith only [congrArg (fun y : ℝ => (J:ℝ)^2*y) (centered_identity f g hx),
    mul_le_mul_of_nonneg_left (spectrum_upper f g hx hb) (sq_nonneg (J:ℝ))]

end TupleTransfer.MeanSquare
