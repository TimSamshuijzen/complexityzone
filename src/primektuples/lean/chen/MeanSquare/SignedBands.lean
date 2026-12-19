import MeanSquare.SeriesBands
import MeanSquare.QuietWidth

/-! A real cross term with the complete singular series. At every
width, replacing the prediction by the finite model costs only a
controlled squared error. -/

open Finset Filter Real
noncomputable section
namespace TupleTransfer.MeanSquare

def pairSignal (x J : ℕ) := band J (centered (2*x+1) x weight weight)
def seriesSignal (x J : ℕ) := band J (predictedSpectrum (2*x+1) x)

/-- Keep the signed product of the measured and predicted real bands. -/
def signedPower (x J : ℕ) :=
  realPower (2*x+1) (pairSignal x J) + realPower (2*x+1) (seriesSignal x J) -
    2 * ∑ j ∈ range (2*x+1), (pairSignal x J j).re * (seriesSignal x J j).re

lemma signedPower_eq (x J : ℕ) :
    signedPower x J = ∑ j ∈ range (2*x+1), ((pairSignal x J j).re - (seriesSignal x J j).re)^2 := by
  rw [signedPower,realPower,realPower,← sum_add_distrib,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

lemma signal_difference (x J j : ℕ) (L : ℝ) :
    (pairSignal x J j).re - (seriesSignal x J j).re =
      (band J (primeError x L) j).re + (band J (modelGap (2*x+1) x L) j).re := by
  rw [← Complex.sub_re,← Complex.add_re]
  apply congrArg Complex.re
  simp only [pairSignal,seriesSignal,band,primeError,modelGap,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  unfold centered spectrum residual
  simp only [ft_sub,corr,mul_sub,sum_sub_distrib,Complex.ofReal_sub]
  ring

theorem signed_comparison (x J : ℕ) (L : ℝ) :
    let P := realPower (2*x+1) (band J (primeError x L))
    let E := power (2*x+1) (band J (modelGap (2*x+1) x L))
    signedPower x J ≤ 2*P + 2*E ∧ P ≤ 2*signedPower x J + 2*E := by
  dsimp only
  rw [signedPower_eq,realPower,power]
  simp only [mul_sum,← sum_add_distrib]
  let A := band J (primeError x L)
  let B := band J (modelGap (2*x+1) x L)
  constructor
  · refine sum_le_sum fun j _ => ?_
    rw [signal_difference x J j L]
    change ((A j).re + (B j).re)^2 ≤ 2*(A j).re^2 + 2*‖B j‖^2
    nlinarith only [sq_nonneg ((A j).re - (B j).re),
      sq_le_sq.mpr ((Complex.abs_re_le_norm (B j)).trans (le_abs_self _))]
  refine sum_le_sum fun j _ => ?_
  rw [signal_difference x J j L]
  change (A j).re^2 ≤ 2*((A j).re + (B j).re)^2 + 2*‖B j‖^2
  nlinarith only [sq_nonneg ((A j).re + 2*(B j).re),
    sq_le_sq.mpr ((Complex.abs_re_le_norm (B j)).trans (le_abs_self _))]

lemma correction_bound :
    ∀ᶠ x : ℕ in atTop, ∀ J : ℕ, 0 < J →
      power (2*x+1) (band J (modelGap (2*x+1) x (scale 2 x))) ≤
        bandScale x J * (1/(scale 2 x)^3) := by
  filter_upwards [double_limit.eventually (accurate_power 2),eventually_gt_atTop 0,
    double_limit.eventually (log_large (64*(cap+6)^2+1))] with x ht hx hh
  intro J hj
  let L := scale 2 x
  have he : 1 ≤ log (2*x:ℕ) := by linarith [sq_nonneg (cap+6)]
  have hs : log (2*x:ℕ) ≤ L := le_self_pow₀ he (by decide : 2 ≠ 0)
  have hl := he.trans hs
  have hp := zero_lt_one.trans_le hl
  have hc : 64*(cap+6)^2 ≤ L^5 := ((show 64*(cap+6)^2 ≤ log (2*x:ℕ) by linarith).trans hs).trans
    (le_self_pow₀ hl (by decide : 5 ≠ 0))
  refine (model_series_power (M:=2*x+1) rfl hx hj hl ht).trans
    (mul_le_mul_of_nonneg_left ?_ (bandScale_nn _ _))
  change 64*((cap+6)/L^4)^2 ≤ 1/L^3
  rw [div_pow,← pow_mul,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  exact (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ L^3)).trans_eq (by ring)

/-- The resulting cross-term bound involves the full singular series,
with no model cutoff in either of the two signals. -/
theorem signed_power_adaptive :
    ∀ᶠ x : ℕ in atTop, ∀ J : ℕ, 0 < J → J ≤ quietWidth x →
      signedPower x J ≤ bandScale x J * (4/(scale 2 x)^3) := by
  filter_upwards [correction_bound,eventually_gt_atTop 0,log_large 1] with x he hx hg
  intro J hj hw
  have hp := power_of_quiet hx hg ((quietWidth_spec x).mono hw)
  rw [power_parts] at hp
  have ha := le_trans (le_add_of_nonneg_right (show 0 ≤ imagPower (2*x+1)
    (band J (primeError x (scale 2 x))) from sum_nonneg fun _ _ => sq_nonneg _)) hp
  refine (signed_comparison x J (scale 2 x)).1.trans ?_
  exact (add_le_add (mul_le_mul_of_nonneg_left ha zero_le_two)
    (mul_le_mul_of_nonneg_left (he J hj) zero_le_two)).trans_eq (by ring)

/-- A sufficient signed target for any further shortening, even
outside the range certified by the one-weight Fourier test. -/
theorem real_of_signed :
    ∀ᶠ x : ℕ in atTop, ∀ H : ℕ, let J := width x H
      signedPower x J ≤ bandScale x J * (4/(scale 2 x)^3) → RealBandBound x H := by
  filter_upwards [correction_bound,double_limit.eventually (log_large 10)] with x he hl
  intro H
  dsimp only
  let L := scale 2 x
  let J := width x H
  intro hs
  have hj : 0 < J := Nat.succ_pos _
  have ht : 10 ≤ L := hl.trans (le_self_pow₀ (by linarith) (by decide : 2 ≠ 0))
  have hp : 0 < L := by linarith
  refine (signed_comparison x J L).2.trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left hs zero_le_two)
    (mul_le_mul_of_nonneg_left (he J hj) zero_le_two)).trans ?_
  change 2*(bandScale x J * (4/L^3)) + 2*(bandScale x J * (1/L^3)) ≤
    bandScale x J * (1/L^2)
  calc
    _ = bandScale x J * (10/L^3) := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (bandScale_nn _ _)
      rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
      exact (mul_le_mul_of_nonneg_right ht (sq_nonneg L)).trans_eq (by ring)

theorem real_band_adaptive :
    ∀ᶠ x : ℕ in atTop, ∀ H : ℕ, shortStart x ≤ H → RealBandBound x H := by
  filter_upwards [width_adaptive,signed_power_adaptive,real_of_signed] with x hw hs hr
  intro H hh
  exact hr H (hs (width x H) (Nat.succ_pos _) (hw H hh))

end TupleTransfer.MeanSquare
