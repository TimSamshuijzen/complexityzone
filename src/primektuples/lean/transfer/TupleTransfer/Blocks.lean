import TupleTransfer.Euler

/-!
# Grouping the Euler factors into exponential intervals

On exp(k) < p ≤ exp(k+1), the damping factor lies between the
consecutive powers r^(k+1) and r^k. All comparisons are finite.
-/

open Filter Topology Finset Real

namespace TupleTransfer.Mertens

noncomputable section

def edge (k : ℕ) := ⌊exp k⌋₊
def primes (k : ℕ) := (edge k + 1).primesBelow
def block (k : ℕ) := mass (edge (k+1)) - mass (edge k)

theorem edge_grows : Tendsto edge atTop atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop)

theorem primes_zero : primes 0 = ∅ := by
  simp [primes,edge]
  decide

theorem primes_mono (k : ℕ) : primes k ⊆ primes (k+1) := by
  have he : edge k ≤ edge (k+1) := Nat.floor_mono
    (exp_le_exp.mpr (Nat.cast_le.mpr (Nat.le_succ k)))
  intro p hp
  obtain ⟨hl,hr⟩ := Nat.mem_primesBelow.mp hp
  exact Nat.mem_primesBelow.mpr ⟨by omega,hr⟩

theorem block_sum (k : ℕ) : block k = ∑ p ∈ primes (k+1) \ primes k, weight p :=
  (sum_sdiff_eq_sub (primes_mono k)).symm

variable {p k : ℕ} {r : ℝ}

theorem powers (hr : 0 < r) (hr' : r < 1) (hp : p ∈ primes (k+1) \ primes k) :
    r^(k+1) ≤ damp r p ∧ damp r p ≤ r^k := by
  obtain ⟨hu,hl⟩ := mem_sdiff.mp hp
  obtain ⟨hu,hp'⟩ := Nat.mem_primesBelow.mp hu
  have hlo : edge k < p := by
    by_contra! h
    exact hl (Nat.mem_primesBelow.mpr ⟨by omega,hp'⟩)
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp'.pos
  have h₁ := (lt_log_iff_exp_lt hp0).mpr (Nat.lt_of_floor_lt hlo)
  have h₂ := (log_le_iff_le_exp hp0).mpr ((Nat.le_floor_iff (exp_pos _).le).mp
    (Nat.le_of_lt_succ hu))
  have he (j : ℕ) : r^j = exp ((j:ℝ) * log r) := by rw [Real.exp_nat_mul,exp_log hr]
  rw [he,he k,damp,exp_le_exp,exp_le_exp]
  exact ⟨mul_le_mul_of_nonpos_right h₂ (log_neg hr hr').le,
    mul_le_mul_of_nonpos_right h₁.le (log_neg hr hr').le⟩

private theorem factor_bounds (hr : 0 < r) (hr' : r < 1) (hp : p ∈ primes (k+1) \ primes k) :
    r * term r p - (-log r) * remainder p ≤ weight p * r^(k+1) ∧
    weight p * r^(k+1) ≤ term r p + (-log r) * remainder p := by
  have hpr := (Nat.mem_primesBelow.mp (mem_sdiff.mp hp).1).2
  obtain ⟨hl,hu⟩ := powers hr hr' hp
  obtain ⟨h₁,h₂⟩ := abs_le.mp (term_error hr hr' hpr)
  have hw : 0 ≤ weight p := le_trans (by positivity) (weight_bounds hpr).1
  constructor
  · have hb := mul_le_mul_of_nonneg_right
      (show term r p - -log r * remainder p ≤ weight p * r^k by
        linarith [mul_le_mul_of_nonneg_left hu hw]) hr.le
    have hc := mul_le_of_le_one_right
      (mul_nonneg (neg_nonneg.mpr (log_neg hr hr').le) (remainder_nonneg hpr)) hr'.le
    rw [pow_succ]
    linarith only [hb,hc]
  linarith only [h₂,mul_le_mul_of_nonneg_left hl hw]

theorem block_bounds (hr : 0 < r) (hr' : r < 1) (N : ℕ) :
    r * (∑ p ∈ primes N, term r p) - (-log r)*allowance ≤
      ∑ k ∈ range N, block k * r^(k+1) ∧
    (∑ k ∈ range N, block k * r^(k+1)) ≤
      (∑ p ∈ primes N, term r p) + (-log r)*allowance := by
  have he (N : ℕ) :
      r * (∑ p ∈ primes N, term r p) - (-log r)*(∑ p ∈ primes N, remainder p) ≤
        ∑ k ∈ range N, block k * r^(k+1) ∧
      (∑ k ∈ range N, block k * r^(k+1)) ≤
        (∑ p ∈ primes N, term r p) + (-log r)*(∑ p ∈ primes N, remainder p) := by
    induction N with
    | zero => simp [primes_zero]
    | succ k ih =>
      have h₁ := sum_le_sum (s := primes (k+1) \ primes k) (fun p hp => (factor_bounds hr hr' hp).1)
      have h₂ := sum_le_sum (s := primes (k+1) \ primes k) (fun p hp => (factor_bounds hr hr' hp).2)
      simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,← sum_mul,← block_sum,
        sum_sdiff_eq_sub (primes_mono k)] at h₁ h₂
      rw [sum_range_succ,block_sum,sum_sdiff_eq_sub (primes_mono k)]
      constructor <;> linarith only [h₁,h₂,ih.1,ih.2]
  have hb : (∑ p ∈ primes N, remainder p) ≤ allowance := remainder_sum _
  have hx := mul_le_mul_of_nonneg_left hb (neg_nonneg.mpr (log_neg hr hr').le)
  exact ⟨(sub_le_sub_left hx _).trans (he N).1,(he N).2.trans (add_le_add_left hx _)⟩

end
end TupleTransfer.Mertens
