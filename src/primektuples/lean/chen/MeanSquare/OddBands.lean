import MeanSquare.EdgePower

/-! Reflection across lag zero. The odd part of the correlation
corresponds to twice the imaginary part of the spectrum. -/

open scoped ComplexConjugate
open Finset Filter Real
noncomputable section
namespace TupleTransfer.MeanSquare

def skew (A : ℕ → ℂ) (j : ℕ) := A j - conj (A j)
def realPower (M : ℕ) (A : ℕ → ℂ) := ∑ j ∈ range M, (A j).re^2
def imagPower (M : ℕ) (A : ℕ → ℂ) := ∑ j ∈ range M, (A j).im^2

variable {M x r : ℕ} {A : ℕ → ℂ}

lemma power_parts (M : ℕ) (A : ℕ → ℂ) :
    power M A = realPower M A + imagPower M A := by
  rw [realPower,imagPower,← sum_add_distrib]
  exact sum_congr rfl fun j _ => by rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply];ring

lemma imag_le (M : ℕ) (A : ℕ → ℂ) : imagPower M A ≤ power M A := by
  rw [power_parts]
  exact le_add_of_nonneg_left (sum_nonneg fun _ _ => sq_nonneg _)

lemma skew_power (M J : ℕ) (A : ℕ → ℂ) :
    power M (band J (skew A)) = 4*imagPower M (band J A) := by
  have he (j) : band J (skew A) j = skew (band J A) j := by simp [skew,band,sum_sub_distrib]
  rw [imagPower,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [he,skew,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.sub_im,Complex.conj_re,Complex.conj_im]
  ring

private lemma phase_reflect (hm : 0 < M) (hr : r ≤ M) (j : ℕ) :
    conj (phase (freq M j) (M-r)) = phase (freq M j) r := by
  have he : phase (freq M j) (M-r) = phase (-freq M j) r := by
    rw [phase,phase,Nat.cast_sub hr,mul_sub,show freq M j * M = j by unfold freq;field_simp,
      sub_eq_add_neg,e_add,(e_eq (j:ℝ)).mpr ⟨j,by simp⟩,one_mul,neg_mul]
  rw [he]
  simp [phase,e,Real.fourierChar_apply,← Complex.exp_conj]
  rw [show (2:ℂ) = 1+1 by norm_num,map_add,map_one]

lemma transform_skew (hm : 0 < M) (hr : r ≤ M) (A : ℕ → ℂ) :
    transform M (skew A) r = transform M A r - conj (transform M A (M-r)) := by
  simp only [transform,skew,mul_sub,sum_sub_distrib,map_sum,map_mul,phase_reflect hm hr]

lemma skew_zero (hz : transform M A 0 = 0) : transform M (skew A) 0 = 0 := by
  have he (α : ℝ) : phase α 0 = 1 := by rw [phase,e_eq];exact ⟨0,by simp⟩
  simp only [transform,he,one_mul] at hz
  simp only [transform,he,one_mul,skew,sum_sub_distrib,← map_sum,hz,map_zero,sub_zero]

def backward (M x : ℕ) (f g : ℕ → ℝ) (r : ℕ) :=
  corr (r-1) f g (M-r) + reverseCorr x f g r

lemma skew_norm (f g : ℕ → ℝ) (hm : M = 2*x+1) (hr : r ∈ Icc 1 x) :
    let A := centered M x f g
    let B := M * |corr x f g r - backward M x f g r|
    ‖transform M (skew A) r‖ = B ∧ ‖transform M (skew A) (M-r)‖ = B := by
  obtain ⟨hp,hh⟩ := mem_Icc.mp hr
  have hM : 0 < M := by omega
  have he : transform M (centered M x f g) r = (M:ℂ)*corr x f g r :=
    centered_invert f g (by omega) hp hh
  dsimp only [backward]
  rw [transform_skew hM (by omega),transform_skew hM (by omega),Nat.sub_sub_self (by omega : r ≤ M),
    he,reverse_invert f g hp hh hm]
  simp only [map_mul,map_natCast,Complex.conj_ofReal,← mul_sub,← Complex.ofReal_sub,norm_mul,
    Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs]
  exact ⟨trivial,by rw [abs_sub_comm]⟩

end TupleTransfer.MeanSquare
