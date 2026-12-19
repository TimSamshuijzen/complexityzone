import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic

/-!
# An elementary bound on integers with many prime factors

Write m = b²a with a squarefree. The terms indexed by b and the divisors
of a alone pay for 2^(Ω(m)/2), including all repeated prime factors.
Summing over multiples first leaves two harmonic sums.
-/

open Finset Real

namespace ChenPairs.FactorMoment
noncomputable section

def weight (N m : ℕ) : ℝ :=
  ∑ b ∈ Icc 1 N, ∑ d ∈ Icc 1 N, if b^2 * d ∣ m then (b:ℝ) else 0

theorem nonneg (N m : ℕ) : 0 ≤ weight N m := by
  unfold weight
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> positivity

private theorem two_pow_le {m : ℕ} (hm : 0 < m) : 2^m.primeFactorsList.length ≤ m := by
  have aux (l : List ℕ) (h : ∀ a ∈ l, Nat.Prime a) : 2^l.length ≤ l.prod := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.length_cons,pow_succ',List.prod_cons]
      exact Nat.mul_le_mul (h a (by simp)).two_le (ih fun b hb => h b (by simp [hb]))
  simpa only [Nat.prod_primeFactorsList hm.ne'] using
    aux m.primeFactorsList (fun _ hp => Nat.prime_of_mem_primeFactorsList hp)

private theorem squarefree_divisors {a : ℕ} (ha : 0 < a) (hs : Squarefree a) :
    2^a.primeFactorsList.length ≤ a.divisors.card := by
  have hh : a.primeFactors.card = a.primeFactorsList.length := by
    rw [← Nat.toFinset_factors,List.toFinset_card_of_nodup
      ((Nat.squarefree_iff_nodup_primeFactorsList ha.ne').mp hs)]
  rw [← hh,Nat.card_divisors ha.ne',← prod_const]
  refine prod_le_prod' fun p hp => ?_
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hp
  exact Nat.succ_le_succ (hp.factorization_pos_of_dvd ha.ne' hd)

theorem factor_bound {m N : ℕ} (hm : 0 < m) (hmN : m ≤ N) :
    (2:ℝ)^m.primeFactorsList.length ≤ weight N m ^ 2 := by
  obtain ⟨a,b,ha,hb,rfl,hs⟩ := Nat.sq_mul_squarefree_of_pos hm
  have hb' : b ≤ N :=
    (Nat.le_of_dvd hm (dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 2 ≠ 0)) a)).trans hmN
  have ha' := (Nat.le_of_dvd hm (dvd_mul_left a (b^2))).trans hmN
  have ht : (b:ℝ) * a.divisors.card ≤ weight N (b^2*a) := by
    unfold weight
    refine le_trans ?_ (single_le_sum
      (f := fun c => ∑ d ∈ Icc 1 N, if c^2*d ∣ b^2*a then (c:ℝ) else 0)
      (fun _ _ => sum_nonneg fun _ _ => by split <;> positivity) (mem_Icc.mpr ⟨hb,hb'⟩))
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro d hd
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,
      (Nat.le_of_dvd ha (Nat.dvd_of_mem_divisors hd)).trans ha'⟩,mul_dvd_mul_left _ (Nat.dvd_of_mem_divisors hd)⟩
  have he : 2^(b^2*a).primeFactorsList.length ≤ (b*a.divisors.card)^2 := by
    rw [(Nat.perm_primeFactorsList_mul (pow_ne_zero 2 hb.ne') ha.ne').length_eq,
      List.length_append,pow_add,mul_pow]
    exact Nat.mul_le_mul (two_pow_le (by positivity))
      ((squarefree_divisors ha hs).trans (Nat.le_self_pow (by decide) _))
  exact le_trans (by exact_mod_cast he : (2:ℝ)^(b^2*a).primeFactorsList.length ≤
    ((b:ℝ)*a.divisors.card)^2) (pow_le_pow_left₀ (by positivity) ht _)

theorem sum_bound (N : ℕ) :
    ∑ i ∈ range N, weight N (i+1) ≤ N * (1 + log N)^2 := by
  have hh := harmonic_le_one_add_log N
  rw [harmonic_eq_sum_Icc,Rat.cast_sum] at hh
  simp only [Rat.cast_inv,Rat.cast_natCast] at hh
  unfold weight
  rw [sum_comm]
  refine le_trans (b := ∑ b ∈ Icc 1 N, ∑ d ∈ Icc 1 N,
    (N:ℝ) * (b:ℝ)⁻¹ * (d:ℝ)⁻¹) ?_ ?_
  · refine sum_le_sum fun b hb => ?_
    rw [sum_comm]
    refine sum_le_sum fun d hd => ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul,Nat.card_multiples]
    have hb' : 0 < b := (mem_Icc.mp hb).1
    have hd' : 0 < d := (mem_Icc.mp hd).1
    refine (mul_le_mul_of_nonneg_right Nat.cast_div_le (Nat.cast_nonneg b)).trans_eq ?_
    push_cast
    field_simp
  simp_rw [← mul_sum,← sum_mul,← mul_sum]
  rw [mul_assoc,← sq]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh 2) (by positivity)

end
end ChenPairs.FactorMoment
