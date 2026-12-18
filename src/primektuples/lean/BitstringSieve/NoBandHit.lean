import BitstringSieve.FactorContrast

/-!
Rough cofactors avoiding a specified set of primes. The index of a
position can retain a, b and the complete factorization pqjf.
NO_BAND_HIT.md gives the analytic hypotheses and their ranges.
-/

open Finset
namespace BitstringSieve.NoBandHit

def hits (B : Finset ℕ) (c : ℕ) := B.filter fun p => p ∣ c

def noneIn (B : Finset ℕ) (c : ℕ) : ℝ :=
  if hits B c = ∅ then 1 else 0

def singleIn (B V : Finset ℕ) (c : ℕ) : ℝ :=
  if (hits B c).card = 1 ∧ hits B c ⊆ V then 1 else 0

def pairs (V : Finset ℕ) (c : ℕ) : ℝ := ((hits V c).card.choose 2 : ℝ)

theorem none_iff {B : Finset ℕ} {c : ℕ} :
    noneIn B c = 1 ↔ ∀ p ∈ B, ¬p ∣ c := by
  simp [noneIn,hits,filter_eq_empty_iff]

theorem union_bound (B : Finset ℕ) (c : ℕ) :
    1 ≤ noneIn B c + ∑ p ∈ B, (if p ∣ c then (1:ℝ) else 0) := by
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  change 1 ≤ noneIn B c + ((hits B c).card:ℝ)
  unfold noneIn
  split
  · exact le_add_of_nonneg_right (by positivity)
  · rename_i h
    rw [zero_add]
    exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr h)

/-- Remove the early band A. Each remaining position either has
no hit, has a single late hit, or pays for an unordered pair. -/
theorem split (A V : Finset ℕ) (c : ℕ) :
    noneIn A c ≤ noneIn (A ∪ V) c + singleIn (A ∪ V) V c + pairs V c := by
  by_cases ha : hits A c = ∅
  · have he : hits (A ∪ V) c = hits V c := by
      unfold hits at *
      rw [filter_union,ha,empty_union]
    have hs : hits V c ⊆ V := filter_subset _ _
    by_cases h : hits V c = ∅
    · simp [noneIn,singleIn,pairs,ha,he,h]
    by_cases h₁ : (hits V c).card = 1
    · simp [noneIn,singleIn,pairs,ha,he,hs,h,h₁]
    have hpos := card_pos.mpr (nonempty_iff_ne_empty.mpr h)
    have h₂ : 0 < (hits V c).card.choose 2 := Nat.choose_pos (by omega)
    simp only [noneIn,singleIn,ha,he,h,h₁,if_true,if_false,false_and,zero_add,pairs]
    exact_mod_cast h₂
  · unfold noneIn singleIn pairs
    rw [if_neg ha]
    split_ifs <;> positivity

/-- An upper test of multiples only has to majorize the rough
indicator on the corresponding progression. -/
theorem sieve_point (B : Finset ℕ) (c : ℕ) (I L : ℝ) (U : ℕ → ℝ)
    (hi : 0 ≤ I) (hl : L ≤ I) (hu : ∀ p ∈ hits B c, I ≤ U p) :
    L - ∑ p ∈ hits B c, U p ≤ I * noneIn B c := by
  have hh := mul_le_mul_of_nonneg_left (union_bound B c) hi
  rw [← sum_filter,mul_one,mul_add,mul_sum] at hh
  have ht : (∑ p ∈ hits B c, I*1) ≤ ∑ p ∈ hits B c, U p :=
    sum_le_sum fun p hp => by simpa using hu p hp
  unfold hits at ht ⊢
  linarith

section Counts
variable {ι : Type*} (T : Finset ι) (w : ι → ℝ) (c : ι → ℕ) (I : ι → ℝ)

/-- The weighted lower estimate is summed with the exact factorization
filter included in w. -/
theorem sieve_sum (B : Finset ℕ) (L : ι → ℝ) (U : ι → ℕ → ℝ)
    (hw : ∀ i ∈ T, 0 ≤ w i) (hi : ∀ i ∈ T, 0 ≤ I i)
    (hl : ∀ i ∈ T, L i ≤ I i)
    (hu : ∀ i ∈ T, ∀ p ∈ hits B (c i), I i ≤ U i p) :
    (∑ i ∈ T, w i * L i) - (∑ i ∈ T, w i * ∑ p ∈ hits B (c i), U i p) ≤
    ∑ i ∈ T, w i * (I i * noneIn B (c i)) := by
  rw [← sum_sub_distrib]
  refine sum_le_sum fun i hi' => ?_
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left
    (sieve_point B (c i) (I i) (L i) (U i) (hi i hi') (hl i hi') (hu i hi')) (hw i hi')

theorem single_reduction (A V : Finset ℕ)
    (hw : ∀ i ∈ T, 0 ≤ w i) (hi : ∀ i ∈ T, 0 ≤ I i) :
    (∑ i ∈ T, w i * I i * noneIn A (c i)) -
      (∑ i ∈ T, w i * I i * pairs V (c i)) ≤
    (∑ i ∈ T, w i * I i * noneIn (A ∪ V) (c i)) +
      ∑ i ∈ T, w i * I i * singleIn (A ∪ V) V (c i) := by
  rw [sub_le_iff_le_add,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun i hi' => ?_
  rw [← mul_add,← mul_add]
  exact mul_le_mul_of_nonneg_left (split A V (c i)) (mul_nonneg (hw i hi') (hi i hi'))

end Counts

/-- A missing hit can be subtracted from the old charge of one
hit, even if only a subset of primes has positive sign. -/
theorem release (B : Finset ℕ) (c : ℕ) :
    ((hits B c).card : ℝ) + noneIn B c ≤ 1 + pairs B c := by
  by_cases h : hits B c = ∅
  · simp [noneIn,h,pairs]
  unfold noneIn pairs
  rw [if_neg h,add_zero]
  have hc : ((hits B c).card : ℝ) ≤ 1 + ((hits B c).card.choose 2 : ℝ) := by
    suffices ∀ n : ℕ, n ≤ 1 + n.choose 2 by exact_mod_cast this (hits B c).card
    intro n
    induction n with
    | zero => omega
    | succ n ih =>
      rw [show 2 = Nat.succ 1 by rfl,Nat.choose_succ_succ,Nat.choose_one_right]
      cases n with
      | zero => norm_num
      | succ n => omega
  exact hc

/-- Exponents for the lower sieve. The split makes the second
modulus have exponent exactly one quarter at the limiting corner. -/
theorem lower_room {A P D : ℝ} (hd : D < 5/8-P-A) :
    let h := 1/4-A
    2*P+(A+h)+2*(D-h) < 1 ∧ 2*P+5*(A+h)+2*(D-h) < 2 := by
  dsimp
  constructor <;> linarith

/-- Put the larger prime and the short extra sieve factor together. -/
theorem upper_room {P M N K : ℝ}
    (hk : K < 1-2*P-M-2*N) (ht : M+K ≤ 1/4) :
    2*P+(M+K)+2*N < 1 ∧ 2*P+5*(M+K)+2*N < 2 := by
  constructor <;> linarith

theorem original_room {P A E : ℝ}
    (hp : P ≤ 206/1000) (ha : A ≤ 202/1000) :
    1-2*P-A-2*E = 2*((1-2*P-A)/2-E) ∧
    386/1000 ≤ 1-2*P-A := by constructor <;> linarith

theorem top_obstruction {P A E K : ℝ}
    (hp : 205/1000 ≤ P) (ha : 201/1000 ≤ A)
    (he : 1945/10000 ≤ E) (hk : 0 ≤ K) :
    1 ≤ 2*P+(A+K)+2*E := by linarith

theorem exchanged_room {P A E : ℝ} (hp : P ≤ 206/1000)
    (ha : A ≤ 191/1000) (he : E ≤ 1/5) :
    6/1000 ≤ 1-2*P-E-2*A := by linarith

theorem proposed_level {P A E : ℝ} (hp : P ≤ 206/1000)
    (ha : A ≤ 202/1000) (hl : 1929/10000 ≤ E) (hr : E ≤ 1/5) :
    let K := 406/1000 - 2*E
    6/1000 ≤ K ∧ K ≤ 202/10000 ∧
    2*P+(A+K)+2*E ≤ 102/100 ∧ 2*P+5*(A+K)+2*E < 2 := by
  dsimp
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

/-- The antiderivative needed for each interval of hit primes. -/
theorem integral_kernel {E T : ℝ} (he : 0 < E) (ht : E < T) :
    1/(E*(T-E)) = (1/E + 1/(T-E))/T := by
  have := he.trans ht
  have := sub_pos.mpr ht
  field_simp

/-- Positive partial sums bound the logarithm from below. -/
theorem log_minor {x : ℝ} (hx : 0 < x) (hx' : x < 1) :
    (∑ k ∈ range 5, 2 * (1 / (2 * (k:ℝ) + 1)) * x^(2*k+1)) ≤
      Real.log ((1+x)/(1-x)) := by
  have h := Real.hasSum_log_sub_log_of_abs_lt_one ((abs_of_pos hx).trans_lt hx')
  rw [Real.log_div (by positivity) (by linarith)]
  rw [← h.tsum_eq]
  exact h.summable.sum_le_tsum _ (fun k _ => by positivity)

theorem rough_lower :
    (6194:ℝ)/1000 < 2 * Real.log ((2169/10000)/(22/300)-1) / (2169/10000) := by
  have h := log_minor (x := 2107/6507) (by norm_num) (by norm_num)
  norm_num [Finset.sum_range_succ] at h ⊢
  linarith

theorem first_cell :
    Real.log ((194/1000)*((194485/1000000)-(1929/10000)) /
      ((1929/10000)*((194485/1000000)-(194/1000)))) / (194485/1000000) <
      (612:ℝ)/100 := by
  rw [div_lt_iff₀ (by norm_num),Real.log_lt_iff_lt_exp (by norm_num)]
  refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 8)
  norm_num [Finset.sum_range_succ,Nat.factorial]

theorem first_gain {lower cost mass : ℝ} (hl : 6194/1000 ≤ lower)
    (hc : cost ≤ 612/100) (hm : 92/1000000 ≤ mass) :
    6/1000000 < mass*(lower-cost) := by
  have hh : 74/1000 ≤ lower-cost := by linarith
  linarith [mul_le_mul_of_nonneg_left hh (show 0 ≤ mass by linarith)]

theorem full_cost :
    2 * Real.log ((1/5)*((406/1000)-2*(1929/10000)) /
      ((1929/10000)*((406/1000)-2*(1/5)))) / (406/1000) < (6159:ℝ)/1000 := by
  rw [div_lt_iff₀ (by norm_num)]
  have he := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 12502/10000) 9
  have hh : Real.log ((1/5)*((406/1000)-2*(1929/10000)) /
      ((1929/10000)*((406/1000)-2*(1/5)))) < 12502/10000 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    norm_num [Finset.sum_range_succ,Nat.factorial] at he ⊢
    linarith
  linarith

theorem single_bounds :
    (6194:ℚ)/1000 - 553/2 * (568/1000)/(22/300) * (3615/100000)^2/2 > 479/100 ∧
    (217:ℚ)/100 - 553/2 * (568/1000)/(22/300) * (3408/100000)^2/2 > 92/100 ∧
    (6194:ℚ)/1000 - 553/2 * (568/1000)/(22/300) * (28/10000) > 19/100 ∧
    (568:ℚ)/1000/(22/300)*(3615/100000) < 28/100 := by norm_num

/-- Conditional only. Delta denotes the actual signed discrepancy
of the upper weights on progressions indexed by the band primes. -/
theorem signed_target {low main δ Z : ℝ} (hl : 6194/1000 ≤ low)
    (hm : main ≤ 616/100) (hδ : δ ≤ 3/100)
    (hz : low - (main+δ) ≤ Z) : 4/1000 ≤ Z := by linarith

/-- A second sufficient condition uses the normalized mass of
the positions with one hit, or the absence of all hits. -/
theorem single_target {one Z : ℝ} (ha : 479/100 ≤ Z+one)
    (hb : one ≤ 476/100) : 3/100 ≤ Z := by linarith

end BitstringSieve.NoBandHit
