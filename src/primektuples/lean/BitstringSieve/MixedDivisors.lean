import BitstringSieve.Mixed

/-!
Möbius inversion for the unsieved partner. A short divisor sum plus a
signed tail on proper divisors gives the prime count with a correction
for higher prime powers. The limit criterion assumes the short main term
and the negligible prime powers, and does not assume a twin asymptotic.
-/
open Finset Real Filter
open scoped Topology
namespace BitstringSieve.Mixed
noncomputable section

def term (b d : ℕ) : ℝ :=
  (ArithmeticFunction.moebius d : ℝ) * log (↑(b/d : ℕ) : ℝ) / log b

def short (b D : ℕ) := ∑ d ∈ b.divisors with d ≤ D, term b d

def tail (b D : ℕ) := ∑ d ∈ b.divisors with D < d ∧ d < b, term b d

def correction (b : ℕ) : ℝ :=
  if b.Prime then 0 else ArithmeticFunction.vonMangoldt b / log b

theorem divisor_identity (b : ℕ) :
    ∑ d ∈ b.divisors, term b d = ArithmeticFunction.vonMangoldt b / log b := by
  unfold term
  rw [← sum_div, ← ArithmeticFunction.moebius_mul_log_eq_vonMangoldt,
    ArithmeticFunction.mul_apply]
  simp only [ArithmeticFunction.intCoe_apply, ArithmeticFunction.log_apply]
  rw [Nat.sum_divisorsAntidiagonal fun i j =>
    (ArithmeticFunction.moebius i : ℝ) * Real.log j]

theorem split_identity (b D : ℕ) :
    short b D + tail b D = ArithmeticFunction.vonMangoldt b / log b := by
  have he : tail b D = ∑ d ∈ b.divisors with ¬d ≤ D, term b d := by
    unfold tail
    rw [sum_filter, sum_filter]
    refine sum_congr rfl fun d hd => ?_
    have h := Nat.mem_divisors.mp hd
    rcases (Nat.le_of_dvd (Nat.pos_of_ne_zero h.2) h.1).eq_or_lt with rfl | hlt
    · simp [term, Nat.div_self (Nat.pos_of_ne_zero h.2)]
    · simp [hlt]
  rw [he, short, sum_filter_add_sum_filter_not, divisor_identity]

theorem tail_prime {b D : ℕ} (hb : b.Prime) (hd : 1 ≤ D) : tail b D = 0 := by
  have he : (b.divisors.filter fun d => D < d ∧ d < b) = ∅ := by
    rw [eq_empty_iff_forall_not_mem]
    intro d h
    obtain ⟨h₁,h₂,h₃⟩ := mem_filter.mp h
    have := (Nat.prime_def_lt.mp hb).2 d h₃ (Nat.mem_divisors.mp h₁).1
    omega
  rw [tail, he, sum_empty]

theorem correction_zero {b : ℕ} (hb : ¬ IsPrimePow b) : correction b = 0 := by
  simp [correction, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hb]

theorem member_identity (b D : ℕ) :
    short b D + tail b D = (if b.Prime then (1:ℝ) else 0) + correction b := by
  rw [split_identity, correction]
  split_ifs with hp
  · have ht := log_pos (by exact_mod_cast hp.one_lt : (1:ℝ) < b)
    rw [ArithmeticFunction.vonMangoldt_apply_prime hp, div_self ht.ne', add_zero]
  · rw [zero_add]

def shortSum (N h : ℕ) (α : ℝ) (D : ℕ) :=
  ∑ a ∈ trials N h α, short (partner h a) D

def tailSum (N h : ℕ) (α : ℝ) (D : ℕ) :=
  ∑ a ∈ trials N h α, tail (partner h a) D

def powerSum (N h : ℕ) (α : ℝ) :=
  ∑ a ∈ trials N h α, correction (partner h a)

theorem mixed_identity (N h : ℕ) (α : ℝ) (D : ℕ) :
    shortSum N h α D + tailSum N h α D =
      ((pairs N h α).card : ℝ) + powerSum N h α := by
  unfold shortSum tailSum powerSum pairs
  rw [← sum_add_distrib]
  simp_rw [member_identity]
  rw [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]

/-- At every finite endpoint the tail can be restricted to composite partners. -/
theorem tailSum_composite (N h : ℕ) (α : ℝ) {D : ℕ} (hd : 1 ≤ D) :
    tailSum N h α D =
      ∑ a ∈ trials N h α with ¬(partner h a).Prime, tail (partner h a) D := by
  rw [tailSum, sum_filter]
  refine sum_congr rfl fun a _ => ?_
  by_cases hp : (partner h a).Prime
  · simp [hp, tail_prime hp hd]
  · simp [hp]

/-- This also covers exponents and divisor thresholds varying with N. -/
theorem limit_iff_tail {α : ℕ → ℝ} {D : ℕ → ℕ} {h : ℕ} {B : ℕ → ℝ} {c : ℝ}
    (hs : Tendsto (fun N => shortSum N h (α N) (D N) / B N) atTop (𝓝 c))
    (hp : Tendsto (fun N => powerSum N h (α N) / B N) atTop (𝓝 0)) :
    Tendsto (fun N => ((pairs N h (α N)).card : ℝ) / B N) atTop (𝓝 c) ↔
    Tendsto (fun N => tailSum N h (α N) (D N) / B N) atTop (𝓝 0) := by
  constructor
  · intro hm
    have ht := (hm.add hp).sub hs
    rw [add_zero, sub_self] at ht
    refine ht.congr' (Eventually.of_forall fun N => ?_)
    dsimp
    rw [← add_div, ← mixed_identity, add_div, add_sub_cancel_left]
  · intro ht
    have hm := (hs.add ht).sub hp
    rw [add_zero, sub_zero] at hm
    refine hm.congr' (Eventually.of_forall fun N => ?_)
    dsimp
    rw [← add_div, mixed_identity, add_div, add_sub_cancel_right]

end
end BitstringSieve.Mixed
