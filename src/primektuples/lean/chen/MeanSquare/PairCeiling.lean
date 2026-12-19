import MeanSquare.Normalizer
import MeanSquare.Detector

/-! A finite upper bound on the weighted prime-pair correlation at every gap through x. -/

open Finset Filter Real
noncomputable section
namespace TupleTransfer.MeanSquare

namespace PairTest

variable {x h T R : ℕ}

def root (x : ℕ) := Nat.findGreatest (fun t => t^8 ≤ x) x
def ceiling (x h : ℕ) := 81 + (243*squareSum^3)*penalty (root x) h
def ceilingRMS := 81 + (243*squareSum^3)*total

lemma ceiling_rms (x t : ℕ) : RMS t (ceiling x) ceilingRMS := by
  have hn := squareSum_nn
  exact (RMS.of_abs (x:=t) (f:=fun _ => 81) (a:=81) (by norm_num) (by norm_num)).add
    ((penalty_rms (root x) t).smul (by positivity))

lemma root_bounds (hx : 0 < x) :
    0 < root x ∧ root x ^ 8 ≤ x ∧ x < (root x + 1)^8 := by
  have h : 1^8 ≤ x := by simpa using (show 1 ≤ x from hx)
  refine ⟨Nat.le_findGreatest (P:=fun t => t^8 ≤ x) hx h,
    Nat.findGreatest_spec (P:=fun t => t^8 ≤ x) hx h,?_⟩
  by_contra! hle
  exact Nat.findGreatest_is_greatest (P:=fun t => t^8 ≤ x) (Nat.lt_succ_self (root x))
    ((Nat.le_self_pow (by decide : 8 ≠ 0) _).trans hle) hle

lemma log_bounds (hx : 0 < x) (ht : 0 < T) (hu : x < (T+1)^8) :
    log (↑(2*x:ℕ)) ^ 2 ≤ 81 * log (↑(T+1:ℕ)) ^ 2 ∧
    log (↑(2*x:ℕ)) ^ 2 ≤ 81 * (T:ℝ)^2 := by
  have hi : 2*x ≤ (T+1)^9 := by
    rw [pow_succ,mul_comm 2]
    exact Nat.mul_le_mul hu.le (by omega)
  have he : log (↑(2*x:ℕ)) ≤ 9 * log (↑(T+1:ℕ)) := by
    have hl := log_le_log (by positivity : 0 < (↑(2*x:ℕ):ℝ))
      (show (↑(2*x:ℕ):ℝ) ≤ ↑(T+1:ℕ) ^ 9 by exact_mod_cast hi)
    rwa [log_pow,show (↑(9:ℕ):ℝ) = 9 by norm_num] at hl
  have h0 := log_nonneg (by exact_mod_cast (show 1 ≤ 2*x by omega) : (1:ℝ) ≤ ↑(2*x:ℕ))
  have hl : log (↑(T+1:ℕ)) ≤ (T:ℝ) := by
    simpa using log_le_sub_one_of_pos (by positivity : 0 < (↑(T+1:ℕ):ℝ))
  constructor
  · exact (pow_le_pow_left₀ h0 he 2).trans_eq (by ring)
  exact (pow_le_pow_left₀ h0 (he.trans (mul_le_mul_of_nonneg_left hl (by norm_num))) 2).trans_eq (by ring)

lemma sieve (hx : 0 < x) (hh : h ≤ x) (hr : 0 < R) (hu : R^4 ≤ x) :
    corr x weight weight h * normalizer R h ≤
      R * log (↑(2*x:ℕ))^2 * normalizer R h + 3*x*log (↑(2*x:ℕ))^2 := by
  let W := normalizer R h
  let L := log (↑(2*x:ℕ))
  have hw : 1 ≤ W := normalizer_one h hr
  have hp := zero_lt_one.trans_le hw
  have he (i) (hi : i ∈ range x) :
      weight (i+1)*weight (i+1+h)*W^2 ≤
        (if i < R then L^2*W^2 else 0)+detector R h (i+1)^2*L^2 := by
    have hi' := mem_range.mp hi
    have ht : weight (i+1)*weight (i+1+h) ≤ L^2 := by
      rw [sq]
      exact mul_le_mul (weight_le (by omega) (by omega)) (weight_le (by omega) (by omega))
        (weight_nonneg _) ((weight_nonneg _).trans (weight_le (by omega : i+1 ≤ 2*x) (by omega)))
    split_ifs with hri
    · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right ht (sq_nonneg _)) (by positivity)
    rw [zero_add]
    by_cases h1 : (i+1).Prime
    · by_cases h2 : (i+1+h).Prime
      · rw [detector_eq h (by omega : R < i+1) h1 h2,mul_comm _ (L^2)]
        exact mul_le_mul_of_nonneg_right ht (sq_nonneg _)
      simp only [show weight (i+1+h) = 0 from if_neg h2,mul_zero,zero_mul]
      positivity
    simp only [show weight (i+1) = 0 from if_neg h1,zero_mul]
    positivity
  have hi := sum_le_sum he
  have hf : (range x).filter (· < R) = range R := by
    have := (Nat.le_self_pow (by decide : 4 ≠ 0) R).trans hu
    ext; simp; omega
  rw [← sum_mul,sum_add_distrib,← sum_filter,hf,sum_const,card_range,nsmul_eq_mul,← sum_mul] at hi
  have hd : ∑ i ∈ range x, detector R h (i+1)^2 ≤ 3*x*W := by
    refine (detector_second R h x).trans ?_
    have ht : (R:ℝ)^4 ≤ x := by exact_mod_cast hu
    change x*W + _ ≤ _
    linarith only [ht,le_mul_of_one_le_right (Nat.cast_nonneg x : (0:ℝ) ≤ x) hw]
  apply (mul_le_mul_iff_left₀ hp).mp
  change corr x weight weight h*W*W ≤ (R*L^2*W+3*x*L^2)*W
  unfold corr
  linarith only [hi,mul_le_mul_of_nonneg_right hd (sq_nonneg L)]

theorem pair_ceiling (hx : 0 < x) (hh : h ≤ x) :
    |corr x weight weight h| ≤ x * ceiling x h := by
  obtain ⟨ht,hl,hu⟩ := root_bounds hx
  let T := root x
  let W := normalizer (T^2) h
  let L := log (↑(2*x:ℕ))
  obtain ⟨h1,h2⟩ := log_bounds hx ht hu
  have he : (T^2)^4 ≤ x := by rw [← pow_mul]; exact hl
  have hw : 0 < W := zero_lt_one.trans_le (normalizer_one h (by positivity))
  have hs : (↑(T^2:ℕ):ℝ)*L^2 ≤ 81*x := by
    have h4 : (T:ℝ)^4 ≤ x := by
      exact_mod_cast (Nat.pow_le_pow_right ht (by decide : 4 ≤ 8)).trans hl
    push_cast
    change L^2 ≤ 81*(T:ℝ)^2 at h2
    linarith only [h4,mul_le_mul_of_nonneg_left h2 (sq_nonneg (T:ℝ))]
  have hv : L^2 ≤ 81*(W*(squareSum^3*penalty T h)) :=
    h1.trans (mul_le_mul_of_nonneg_left (normalizer_lower T h) (by norm_num))
  rw [abs_of_nonneg (show 0 ≤ corr x weight weight h from
    sum_nonneg fun _ _ => mul_nonneg (weight_nonneg _) (weight_nonneg _))]
  apply (mul_le_mul_iff_left₀ hw).mp
  refine (sieve hx hh (by positivity) he).trans ?_
  change (↑(T^2:ℕ):ℝ)*L^2*W+3*x*L^2 ≤ x*(81+243*squareSum^3*penalty T h)*W
  linarith only [mul_le_mul_of_nonneg_right hs hw.le,
    mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg x : (0:ℝ) ≤ x)]

end PairTest

end TupleTransfer.MeanSquare
