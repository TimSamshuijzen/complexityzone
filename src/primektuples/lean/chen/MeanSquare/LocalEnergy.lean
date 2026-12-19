import MeanSquare.RealBands

/-! Local energy of the Fourier error of a single prime weight.
The model is subtracted before taking absolute values. -/

open scoped ComplexConjugate
open Finset Filter Real
noncomputable section
namespace TupleTransfer.MeanSquare

def localEnergy (M N J j : ℕ) (f : ℕ → ℝ) :=
  ∑ t ∈ range J, ‖ft f N (freq M (j+t))‖^2

def Quiet (x J : ℕ) : Prop :=
  ∀ j ∈ range (2*x+1), localEnergy (2*x+1) (2*x) J j (residual (scale 2 x)) ≤
    (x:ℝ)^2 / (scale 2 x)^4

variable {M N J x H : ℕ}

lemma ft_period (hm : 0 < M) (f : ℕ → ℝ) (N j : ℕ) :
    ft f N (freq M (j+M)) = ft f N (freq M j) := by
  simp only [ft,phase_period hm]

lemma localEnergy_le (f : ℕ → ℝ) (j : ℕ) (hn : N < M) (hj : J ≤ M) :
    localEnergy M N J j f ≤ M * energy N f := by
  rw [← parseval f hn,← roll (F:=fun i => ‖ft f N (freq M i)‖^2)
    (fun i => by rw [ft_period (by omega : 0 < M)]) j]
  unfold localEnergy
  simp only [add_comm j]
  exact sum_le_sum_of_subset_of_nonneg (range_mono hj) fun _ _ _ => sq_nonneg _

lemma localEnergy_sum (f : ℕ → ℝ) (hn : N < M) (J : ℕ) :
    ∑ j ∈ range M, localEnergy M N J j f = J * (M * energy N f) := by
  have he (t : ℕ) : ∑ j ∈ range M, ‖ft f N (freq M (j+t))‖^2 = M * energy N f :=
    (roll (F:=fun i => ‖ft f N (freq M i)‖^2)
      (fun i => by rw [ft_period (by omega : 0 < M)]) t).trans (parseval f hn)
  unfold localEnergy
  rw [sum_comm]
  simp only [he,sum_const,card_range,nsmul_eq_mul]

lemma band_centered_identity (f g : ℕ → ℝ) (hx : 2*x < M) (J : ℕ) :
    power M (band J (centered M x f g)) + (J:ℝ)^2*M*corr x f g 0 ^ 2 =
      power M (band J (spectrum M x f g)) := by
  have hm : 0 < M := by omega
  have hp (j) : spectrum M x f g (j+M) = spectrum M x f g j := by
    simp only [spectrum,ft_neg,ft_period hm]
  have hc := band_identity J (centered_period hm x f g)
  have he : variation M J (centered M x f g) = variation M J (spectrum M x f g) := by
    simp only [variation,centered,sub_sub_sub_cancel_right]
  rw [he] at hc
  linarith only [hc,band_identity J hp,congrArg (fun y : ℝ => (J:ℝ)^2*y)
    (centered_identity f g hx)]

theorem band_local_energy (f g : ℕ → ℝ) (hx : 2*x < M) {B : ℝ}
    (hb : ∀ j ∈ range M, localEnergy M (2*x) J j g ≤ B) :
    power M (band J (centered M x f g)) ≤ J * (M*energy x f) * B := by
  refine (le_add_of_nonneg_right (show 0 ≤ (J:ℝ)^2*M*corr x f g 0 ^ 2 by positivity)).trans ?_
  rw [band_centered_identity f g hx,← localEnergy_sum f (show x < M by omega) J,sum_mul]
  refine sum_le_sum fun j hj => ?_
  have he : ‖band J (spectrum M x f g) j‖^2 ≤
      localEnergy M x J j f * localEnergy M (2*x) J j g := by
    unfold band
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
    simp only [spectrum,norm_mul,ft_neg,RCLike.norm_conj]
    exact sum_mul_sq_le_sq_mul_sq _ _ _
  exact he.trans (mul_le_mul_of_nonneg_left (hb j hj) (sum_nonneg fun _ _ => sq_nonneg _))

lemma Quiet.mono (hq : Quiet x J) {I : ℕ} (hi : I ≤ J) : Quiet x I := by
  intro j hj
  exact (sum_le_sum_of_subset_of_nonneg (range_mono hi)
    (fun _ _ _ => sq_nonneg _)).trans (hq j hj)

theorem power_of_quiet (hx : 0 < x) (hg : 1 ≤ log x) (hq : Quiet x J) :
    power (2*x+1) (band J (primeError x (scale 2 x))) ≤ bandScale x J * (1/(scale 2 x)^3) := by
  let L := scale 2 x
  let M := 2*x+1
  have hp : 0 < log x := by linarith
  have he : log x ≤ log (2*x:ℕ) := log_le_log (by positivity)
    (by exact_mod_cast (show x ≤ 2*x by omega))
  have hl : 0 < L := pow_pos (hp.trans_le he) _
  have hw : energy x weight ≤ (x:ℝ)*L :=
    (RMS.of_abs (x:=x) (f:=weight) (hp.trans_le he).le (fun i hi => by
      rw [abs_of_nonneg (weight_nonneg _)]
      exact (weight_le (mem_Icc.mp hi).2 hx).trans he)).le
  refine (band_local_energy weight (residual L) (by omega : 2*x < M) hq).trans ?_
  change (J:ℝ)*(M*energy x weight)*(x^2/L^4) ≤ (M:ℝ)^2*x^2*J*(1/L^3)
  have hm : (x:ℝ) ≤ M := by exact_mod_cast (show x ≤ M by omega)
  calc
    _ ≤ (J:ℝ)*(M*(M*L))*(x^2/L^4) := by
      have := hw.trans (mul_le_mul_of_nonneg_right hm hl.le)
      gcongr
    _ = _ := by field_simp

theorem real_of_quiet (hx : 0 < x) (hg : 1 ≤ log x) (hq : Quiet x (width x H)) :
    RealBandBound x H := by
  have he : log x ≤ log (2*x:ℕ) := log_le_log (by positivity)
    (by exact_mod_cast (show x ≤ 2*x by omega))
  have hl : 1 ≤ scale 2 x := one_le_pow₀ (hg.trans he)
  have hi := power_of_quiet hx hg hq
  rw [power_parts] at hi
  refine (le_add_of_nonneg_right (show 0 ≤ imagPower (2*x+1)
    (band (width x H) (primeError x (scale 2 x))) from sum_nonneg fun _ _ => sq_nonneg _)).trans
      (hi.trans (mul_le_mul_of_nonneg_left ?_ (bandScale_nn _ _)))
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hl (by decide))

end TupleTransfer.MeanSquare
