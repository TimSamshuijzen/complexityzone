import MeanSquare.MeanScale

/-! Only full intervals away from the endpoints and coprime residues
are needed in the prime-distribution input. -/

open Chen.BombieriVinogradov
open Finset Filter Real
noncomputable section
namespace TupleTransfer.MeanSquare

namespace Sliding

def primeDiff (Y t q a : ℕ) :=
  progressionTheta t q a - progressionTheta (t-Y) q a - (Y:ℝ)/q.totient

def variance (N Y q : ℕ) :=
  ∑ t ∈ Icc (2*Y) N, ∑ a ∈ range q with a.Coprime q, (primeDiff Y t q a)^2

def InteriorMean (N Y : ℕ) (L : ℝ) : Prop :=
  ∀ q : ℕ, 0 < q → q ≤ radius L → q * variance N Y q ≤ ((N:ℝ)/2)*((Y:ℝ)/L^4)^2

variable {N Y q t a : ℕ} {L B : ℝ} {r : ℚ}

lemma change_eq (N Y t q a : ℕ) :
    changeIn N Y t q a =
      (∑ i ∈ Ico (min N (t-Y)) (min N t),
        if i+1 ≡ a [MOD q] then weight (i+1) else 0) -
        ((min N t:ℕ) - (min N (t-Y):ℕ):ℝ)*rate q a := by
  simp only [changeIn,deviation,theta_eq]
  rw [sum_Ico_eq_sub _ (show min N (t-Y) ≤ min N t by omega)]
  ring

lemma change_bound (hn : 0 < N) (hg : 1 ≤ log N) (hq : 0 < q) (Y t a : ℕ) :
    |changeIn N Y t q a| ≤ 2*((log N)^2)*Y := by
  let u := min N t
  let v := min N (t-Y)
  have he : v ≤ u := by unfold v u;omega
  have hd : ((u-v:ℕ):ℝ) ≤ Y := by exact_mod_cast (show u-v ≤ Y by unfold v u;omega)
  have hr : |rate q a| ≤ 1 := by
    rw [rate_eq hq]
    split_ifs
    · have h : (1:ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
      rw [abs_of_nonneg (by positivity)]
      exact div_le_self zero_le_one h
    simp
  have ht : |((u:ℝ)-v)*rate q a| ≤ Y := by
    rw [abs_mul,← Nat.cast_sub he,abs_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_right (by positivity) hr).trans hd
  rw [change_eq]
  apply (abs_sub _ _).trans
  apply (add_le_add (abs_sum_le_sum_abs _ _) ht).trans
  refine (add_le_add_left (sum_le_sum (g:=fun _ => log N) ?_) _).trans ?_
  · intro i hi
    have := (mem_Ico.mp hi).2
    split_ifs
    · rw [abs_of_nonneg (weight_nonneg _)]
      exact weight_le (by omega) hn
    rw [abs_zero]
    linarith
  rw [sum_const,Nat.card_Ico,nsmul_eq_mul]
  have hL : log N ≤ (log N)^2 := le_self_pow₀ hg (by decide)
  have hb : ((u-v:ℕ):ℝ) * log N ≤ Y*((log N)^2) := by gcongr
  change ((u-v:ℕ):ℝ)*log N+Y ≤ _
  linarith only [hb,mul_le_mul_of_nonneg_left (hg.trans hL) (Nat.cast_nonneg (α:=ℝ) Y)]

lemma change_zero (ht : N+Y ≤ t) (q a : ℕ) : changeIn N Y t q a = 0 := by
  rw [changeIn,min_eq_left (show N ≤ t by omega),min_eq_left (show N ≤ t-Y by omega),
    sub_self]

lemma change_interior (ht : t ∈ Icc (2*Y) N) (hq : 0 < q) (hy : q ≤ Y) (a : ℕ) :
    changeIn N Y t q a = if a.Coprime q then primeDiff Y t q a else 0 := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp ht
  by_cases h : a.Coprime q
  · rw [if_pos h,changeIn,min_eq_right hu,min_eq_right (by omega : t-Y ≤ N),
      deviation,deviation,rate_eq hq,if_pos h,primeDiff,Nat.cast_sub (by omega : Y ≤ t)]
    ring
  rw [if_neg h,change_eq,rate_eq hq,if_neg h,mul_zero,sub_zero]
  refine sum_eq_zero fun i hi => ?_
  have hi' := (mem_Ico.mp hi).1
  split_ifs with ha
  · unfold weight
    rw [if_neg]
    intro hp
    have hd : i+1 ∣ q := by
      by_contra he
      have hh := hp.coprime_iff_not_dvd.mpr he
      exact h (ha.gcd_eq.symm.trans hh)
    have := Nat.le_of_dvd hq hd
    omega
  rfl

lemma twist_square (N Y t : ℕ) (r : ℚ) :
    ‖twist N Y t r‖^2 ≤ r.den * ∑ a ∈ range r.den, (changeIn N Y t r.den a)^2 := by
  have ht := norm_sum_le (range r.den)
    (fun a => (changeIn N Y t r.den a:ℂ)*phase (r:ℝ) a)
  simp only [norm_mul,phase_norm,mul_one,Complex.norm_real,Real.norm_eq_abs] at ht
  apply (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans
  simpa only [one_mul,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one,sq_abs] using
    sum_mul_sq_le_sq_mul_sq (range r.den) (fun _ => (1:ℝ))
      (fun a => |changeIn N Y t r.den a|)

lemma twist_inside (hy : r.den ≤ Y) (N : ℕ) :
    ∑ t ∈ Icc (2*Y) N, ‖twist N Y t r‖^2 ≤ r.den * variance N Y r.den := by
  rw [variance,mul_sum]
  refine sum_le_sum fun t ht => (twist_square N Y t r).trans_eq ?_
  simp only [change_interior ht r.den_pos hy,sum_filter,ite_pow,zero_pow (by decide : 2 ≠ 0)]

end Sliding

end TupleTransfer.MeanSquare
