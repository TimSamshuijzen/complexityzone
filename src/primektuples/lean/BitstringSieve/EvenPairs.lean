import BitstringSieve.MixedComplement
import BitstringSieve.Main

/-!
The finite and limit arguments of EVEN_PAIRS.md. The three
first moments and the uniform weighted bound are analytic inputs.
-/
open Finset Filter
open scoped Topology
namespace BitstringSieve.EvenPairs
open Mixed.Complement
noncomputable section

def prime (n : ℕ) : ℝ := if n.Prime then 1 else 0

/-- Keep the prime value at 2, which cannot occur in a twin pair. -/
def whole (n : ℕ) : ℝ :=
  if Odd n ∧ Squarefree n ∧ 1 < n then score n else prime n

def residual (n : ℕ) : ℝ :=
  if Odd n ∧ Squarefree n ∧ 1 < n ∧ Even n.primeFactors.card then score n else 0

theorem residual_support {n : ℕ} (h : residual n ≠ 0) :
    Odd n ∧ Squarefree n ∧ 1 < n ∧ Even n.primeFactors.card ∧ ¬ n.Prime := by
  unfold residual at h
  split_ifs at h with hc
  · obtain ⟨ho,hs,hn,he⟩ := hc
    refine ⟨ho,hs,hn,he,fun hp => ?_⟩
    rw [isPrimePow_iff_card_primeFactors_eq_one.mp hp.isPrimePow] at he
    simp at he
  · exact (h rfl).elim

theorem split_score (n : ℕ) : whole n = prime n + residual n := by
  by_cases hc : Odd n ∧ Squarefree n ∧ 1 < n
  · rw [whole, if_pos hc]
    obtain ⟨ho,hs,hn⟩ := hc
    by_cases hp : n.Prime
    · have h₁ := isPrimePow_iff_card_primeFactors_eq_one.mp hp.isPrimePow
      simp [prime, hp, residual, h₁, score_power hn h₁]
    have h₁ : n.primeFactors.card ≠ 1 :=
      fun h => hp (Nat.squarefree_and_prime_pow_iff_prime.mp
        ⟨hs,isPrimePow_iff_card_primeFactors_eq_one.mpr h⟩)
    rw [prime, if_neg hp, zero_add]
    by_cases he : Even n.primeFactors.card
    · exact (if_pos ⟨ho,hs,hn,he⟩ : residual n = score n).symm
    have hod := Nat.not_even_iff_odd.mp he
    have h₂ : 2 ≤ n.primeFactors.card := by obtain ⟨k,hk⟩ := hod; omega
    simp [residual, he, score, odd_zero h₂ hod]
  · have h : residual n = 0 := by
      by_contra hn
      obtain ⟨ho,hs,hgt,_⟩ := residual_support hn
      exact hc ⟨ho,hs,hgt⟩
    rw [whole, if_neg hc, h, add_zero]

def mass (f g : ℕ → ℝ) (x : ℕ) :=
  ∑ n ∈ range (x+1), f n * g (n+2)

theorem prime_mass (x : ℕ) : mass prime prime x = (tupleCount {0,2} x : ℝ) := by
  unfold tupleCount mass
  rw [← sum_boole]
  apply sum_congr rfl
  intro n _
  by_cases h : n.Prime <;> simp [prime, h]

theorem identity (x : ℕ) :
    mass residual residual x = (tupleCount {0,2} x : ℝ) +
    mass whole whole x - mass prime whole x - mass whole prime x := by
  rw [← prime_mass]
  simp only [mass, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun n _ => by rw [split_score, split_score]; ring

def scale (x : ℕ) := 2 * twinConstant * x / Real.log x ^ 2
def ratio (f g : ℕ → ℝ) (x : ℕ) := mass f g x / scale x

/-- This transfer uses all starts with exactly the endpoint of tupleCount. -/
theorem twin_iff
    (hh : Tendsto (ratio whole whole) atTop (𝓝 4))
    (ph : Tendsto (ratio prime whole) atTop (𝓝 2))
    (hp : Tendsto (ratio whole prime) atTop (𝓝 2)) :
    HardyLittlewood {0,2} ↔ Tendsto (ratio residual residual) atTop (𝓝 1) := by
  constructor
  · intro h
    have t : Tendsto (fun x => (tupleCount {0,2} x : ℝ) / scale x) atTop (𝓝 1) :=
      twin_prime_asymptotic_of_hardyLittlewood h
    have he := ((t.add hh).sub ph).sub hp
    norm_num at he
    refine he.congr' (Eventually.of_forall fun x => ?_)
    simp only [ratio, identity]
    ring
  · intro h
    unfold HardyLittlewood
    rw [singularSeries_twin, show ({0,2} : Finset ℕ).card = 2 by decide]
    have he := ((h.sub hh).add ph).add hp
    norm_num at he
    refine he.congr' (Eventually.of_forall fun x => ?_)
    simp only [ratio, identity, scale]
    ring

/-- An exponential moment controls the absolute cost, including
any sublist of the omitted pairs selected after seeing the scores. -/
theorem tail {ι : Type*} (I J : Finset ι) (h : J ⊆ I) (w : ι → ℝ) (r : ι → ℕ)
    (m : ℕ) (hm : ∀ i ∈ J, m ≤ r i) {z : ℝ} (hz : 1 ≤ z) :
    z^m * (∑ i ∈ J, |w i|) ≤ ∑ i ∈ I, z^(r i) * |w i| := by
  have hz' : 0 ≤ z := by linarith
  rw [mul_sum]
  refine le_trans (sum_le_sum (s := J) (g := fun i => z^(r i) * |w i|) ?_) ?_
  · exact fun i hi => mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hz (hm i hi)) (abs_nonneg _)
  · exact sum_le_sum_of_subset_of_nonneg h (fun i _ _ => by positivity)

/-- Use a rational upper bound for sqrt 2 in the frequency sum. -/
theorem margin :
    2 < (99/70 : ℚ)^2 ∧ (99/70 : ℚ)*(103/100) + 1/40 < 3/2 ∧
    (1/500 : ℚ) < (1/4)*(1/101) := by norm_num

end
end BitstringSieve.EvenPairs
