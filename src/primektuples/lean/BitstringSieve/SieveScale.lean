import Mathlib.Data.Complex.ExponentialBounds
import BitstringSieve.Legendre

/-!
An elementary scale for the error in the sieve recurrence.  The extra sum gives
a guaranteed increment at *each* prime, even when two primes are very close.
-/

open Finset Real

namespace BitstringSieve
namespace Depth

noncomputable section

def scale (n : ℕ) : ℝ :=
  1 + log (prm n) + ∑ i ∈ range n, log (prm (i+1)) / prm (i+1)

theorem log_prm_nonneg (n : ℕ) : 0 ≤ log (prm n) :=
  log_nonneg (by exact_mod_cast prm_pos n : (1 : ℝ) ≤ prm n)

theorem scale_lower (n : ℕ) : 1 + log (prm n) ≤ scale n :=
  le_add_of_nonneg_right <| sum_nonneg fun _ _ =>
    div_nonneg (log_prm_nonneg _) (Nat.cast_nonneg _)

theorem scale_pos (n : ℕ) : 0 < scale n := by
  linarith [scale_lower n, log_prm_nonneg n]

theorem log_divisors_le (n a : ℕ) (ha : 0 < a) :
    (∑ i ∈ range n, if prm (i+1) ∣ a then log (prm (i+1)) else 0) ≤ log a := by
  rw [← sum_filter]
  let S := (range n).filter (fun i => prm (i+1) ∣ a)
  have hsub : S.image (fun i => prm (i+1)) ⊆ a.primeFactors := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
    exact Nat.mem_primeFactors.mpr ⟨prm_succ_prime _, (mem_filter.mp hi).2, ha.ne'⟩
  have he : ∏ i ∈ S, prm (i+1) ∣ a := by
    change (∏ i ∈ S, id (prm (i+1))) ∣ a
    rw [← prod_image (f := @id ℕ) (show Set.InjOn (fun i => prm (i+1)) (S : Set ℕ) from
      fun _ _ _ _ h => Nat.succ.inj (prm_strictMono.injective h))]
    exact (prod_dvd_prod_of_subset _ _ id hsub).trans (Nat.prod_primeFactors_dvd a)
  have hp : 0 < ∏ i ∈ S, prm (i+1) := prod_pos fun i _ => prm_pos _
  rw [← Real.log_prod _ (fun i => (prm (i+1) : ℝ))
    (fun i _ => Nat.cast_ne_zero.mpr (prm_pos _).ne'), ← Nat.cast_prod]
  exact log_le_log (by exact_mod_cast hp) (by exact_mod_cast Nat.le_of_dvd ha he)

/-- Count each prime once for every multiple in [1,P]. -/
theorem weighted_log_bound (n : ℕ) :
    (∑ i ∈ range n, log (prm (i+1)) / prm (i+1)) ≤ 2 * log (prm n) := by
  let P := prm n
  have hP : (0 : ℝ) < P := Nat.cast_pos.mpr (prm_pos n)
  have step (i : ℕ) (hi : i ∈ range n) :
      (P : ℝ) * (log (prm (i+1)) / prm (i+1)) ≤
        2 * ∑ a ∈ Icc 1 P, if prm (i+1) ∣ a then log (prm (i+1)) else 0 := by
    let p := prm (i+1)
    have hpos : 0 < p := prm_pos _
    have hle : p ≤ P := prm_strictMono.monotone (mem_range.mp hi)
    let T := (Icc 1 P).filter (fun a => p ∣ a)
    have hcard : P / p ≤ T.card := by
      rw [← card_range (P / p)]
      apply card_le_card_of_injOn (fun j => p * (j+1))
      · intro j hj
        have h := Nat.mul_le_mul_left p (show j+1 ≤ P / p from mem_range.mp hj)
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hpos (Nat.succ_pos _),
          h.trans (Nat.mul_div_le _ _)⟩, dvd_mul_right _ _⟩
      · exact fun _ _ _ _ h => Nat.succ.inj (Nat.eq_of_mul_eq_mul_left hpos h)
    have hbound : P ≤ 2 * T.card * p := by
      have h1 := Nat.div_pos hle hpos
      have h2 := Nat.mul_le_mul_left p (show P / p + 1 ≤ 2 * T.card by omega)
      rw [mul_comm _ p]
      exact (Nat.lt_mul_div_succ P hpos).le.trans h2
    have hreal : (P : ℝ) / p ≤ 2 * T.card :=
      (div_le_iff₀ (Nat.cast_pos.mpr hpos)).mpr (by exact_mod_cast hbound)
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    convert mul_le_mul_of_nonneg_right hreal (log_prm_nonneg (i+1)) using 1 <;> ring
  apply le_of_mul_le_mul_left _ hP
  rw [mul_sum]
  refine (sum_le_sum step).trans ?_
  rw [← mul_sum, sum_comm]
  have h := sum_le_sum (s := Icc 1 P) (fun a ha =>
    (log_divisors_le n a (mem_Icc.mp ha).1).trans
      (log_le_log (Nat.cast_pos.mpr (mem_Icc.mp ha).1 : (0 : ℝ) < a)
        (Nat.cast_le.mpr (mem_Icc.mp ha).2)))
  rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at h
  change 2 * _ ≤ (P : ℝ) * (2 * log P)
  linarith

theorem scale_upper (n : ℕ) : scale n ≤ 3 * (1 + log (prm n)) := by
  unfold scale
  linarith [weighted_log_bound n]

theorem scale_step (n : ℕ) :
    scale n * (1 + 1 / (9 * (prm (n+1) : ℝ))) ≤ scale (n+1) := by
  have hm := log_le_log (Nat.cast_pos.mpr (prm_pos n) : (0 : ℝ) < prm n)
    (Nat.cast_le.mpr (prm_lt_succ n).le)
  have h2 := log_le_log (by norm_num : (0 : ℝ) < 2)
    (by exact_mod_cast (prm_succ_prime n).two_le : (2 : ℝ) ≤ prm (n+1))
  have hb : scale n ≤ 9 * log (prm (n+1)) := by
    linarith [log_two_gt_d9, scale_upper n]
  have h : scale n * (1 / (9 * (prm (n+1) : ℝ))) ≤ log (prm (n+1)) / prm (n+1) := by
    have hp : (0 : ℝ) < prm (n+1) := Nat.cast_pos.mpr (prm_pos _)
    rw [show scale n * (1 / (9 * (prm (n+1) : ℝ))) = scale n / 9 / prm (n+1) by ring]
    exact div_le_div_of_nonneg_right (by linarith) hp.le
  unfold scale at h ⊢
  rw [sum_range_succ]
  linarith

end
end Depth
end BitstringSieve
