import Multisets.PrimeCoverage
import Mathlib.NumberTheory.SumPrimeReciprocals

/-!
# Removing the twin endpoints

For each finite set of odd primes, use the fixed-modulus prime number
theorem in the form of its avoidance density. The elementary argument
below lets the finite set grow only after taking the limit in the row.
-/

open Filter Topology Finset

namespace Multisets

def OddModuli (S : Finset ℕ) : Prop := ∀ p ∈ S, p.Prime ∧ 3 ≤ p

noncomputable def survivors (r : ℕ) (S : Finset ℕ) :=
  (rowPrimes r).filter (fun t => ∀ p ∈ S, ¬p ∣ t-2)

noncomputable def avoidance (S : Finset ℕ) : ℝ :=
  ∏ p ∈ S, (1 - 1 / ((p:ℝ)-1))

/-- The fixed-modulus input after the Chinese remainder theorem. -/
def FixedResidues : Prop :=
  ∀ S : Finset ℕ, OddModuli S →
    Tendsto (fun r => ((survivors r S).card : ℝ) / r) atTop (𝓝 (avoidance S))

variable {S : Finset ℕ}

/-- A twin upper endpoint removed by the sieve must be p+2 for p in S. -/
theorem twinCount_le_survivors (r : ℕ) (hs : OddModuli S) :
    twinCount (rowPrime r) ≤ (survivors r S).card + S.card := by
  rw [← card_twinEnds]
  have sub : twinEnds r ⊆ survivors r S ∪ S.image (· + 2) := by
    intro t ht
    by_cases h : ∀ p ∈ S, ¬ p ∣ t-2
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨twinEnds_subset r ht,h⟩))
    push_neg at h
    obtain ⟨p,hp,hd⟩ := h
    obtain ⟨pt,pq,_⟩ := mem_twinEnds.mp ht
    have := (Nat.prime_dvd_prime_iff_eq (hs p hp).1 pq).mp hd
    exact mem_union.mpr (Or.inr (mem_image.mpr ⟨p,hp,by rw [this,Nat.sub_add_cancel pt.two_le]⟩))
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))

/-- Disjoint blocks of odd primes with reciprocal sum at least 1/2. -/
private theorem large_sum (n : ℕ) :
    ∃ S : Finset ℕ, OddModuli S ∧ (n:ℝ)/2 ≤ ∑ p ∈ S, (1:ℝ)/p := by
  induction n with
  | zero => exact ⟨∅, by simp [OddModuli], by simp⟩
  | succ n ih =>
    obtain ⟨S,hs,h⟩ := ih
    obtain ⟨N,hN⟩ := exists_nat_subset_range S
    let k := N+3
    let B := (4^(k.primesBelow.card + 1)).succ.primesBelow \ k.primesBelow
    have hb (p) (hp : p ∈ B) : p.Prime ∧ k ≤ p := by
      obtain ⟨hy,hz⟩ := mem_sdiff.mp hp
      have pp := (Nat.mem_primesBelow.mp hy).2
      exact ⟨pp,le_of_not_gt (fun hl => hz (Nat.mem_primesBelow.mpr ⟨hl,pp⟩))⟩
    have hdis : Disjoint S B := by
      rw [Finset.disjoint_left]
      intro p hp hp'
      have := mem_range.mp (hN hp)
      have := (hb p hp').2
      unfold k at *
      omega
    refine ⟨S ∪ B,?_,?_⟩
    · intro p hp
      rcases mem_union.mp hp with hp | hp
      · exact hs p hp
      · exact ⟨(hb p hp).1,(show 3 ≤ k by unfold k; omega).trans (hb p hp).2⟩
    rw [sum_union hdis, Nat.cast_succ, add_div]
    exact add_le_add h (one_half_le_sum_primes_ge_one_div k)

private theorem avoidance_bound (hs : OddModuli S) :
    0 ≤ avoidance S ∧ avoidance S * (1 + ∑ p ∈ S, (1:ℝ)/p) ≤ 1 := by
  induction S using Finset.induction_on with
  | empty => simp [avoidance]
  | @insert p S hp ih =>
    obtain ⟨hn,hb⟩ := ih (fun q hq => hs q (mem_insert_of_mem hq))
    have h3 : (3:ℝ) ≤ p := by exact_mod_cast (hs p (mem_insert_self _ _)).2
    have h0 : (0:ℝ) < p := by linarith
    have h1 : (0:ℝ) < p-1 := by linarith
    let a := 1 - 1 / ((p:ℝ)-1)
    have ha : 0 ≤ a := sub_nonneg.mpr ((div_le_iff₀ h1).mpr (by linarith))
    have ht : a * (1 + 1/(p:ℝ)) ≤ 1 := by
      unfold a
      field_simp
      rw [div_le_iff₀ (mul_pos h1 h0)]
      linarith
    have he : avoidance (insert p S) = a * avoidance S := prod_insert hp
    rw [he, sum_insert hp]
    refine ⟨mul_nonneg ha hn,?_⟩
    let y := ∑ q ∈ S, (1:ℝ)/q
    have hy : 0 ≤ y := by unfold y; positivity
    calc
      _ ≤ (a * avoidance S) * ((1+1/(p:ℝ)) * (1+y)) := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg ha hn)
        change 1 + (1/(p:ℝ) + y) ≤ _
        nlinarith [mul_nonneg (by positivity : 0 ≤ 1/(p:ℝ)) hy]
      _ = a * (1+1/(p:ℝ)) * (avoidance S * (1+y)) := by ring
      _ ≤ 1 := mul_le_one₀ ht (by positivity) hb

/-- Finitely many odd primes suffice for any prescribed avoidance density. -/
theorem exists_small_avoidance {b : ℝ} (hb : 0 < b) :
    ∃ S : Finset ℕ, OddModuli S ∧ avoidance S < b := by
  obtain ⟨n,hn⟩ := exists_nat_gt (2/b)
  obtain ⟨S,hs,hS⟩ := large_sum n
  obtain ⟨hnn,hb'⟩ := avoidance_bound hs
  have ha : avoidance S < b := by
    rw [div_lt_iff₀ hb] at hn
    by_contra! hle
    have := mul_le_mul hle (show (n:ℝ)/2 ≤ 1 + ∑ p ∈ S, (1:ℝ)/p by linarith)
      (by positivity) hnn
    nlinarith
  exact ⟨S,hs,ha⟩

theorem sparseTwins_of_residues (h : FixedResidues) : SparseTwins := by
  unfold SparseTwins
  rw [tendsto_order]
  constructor
  · intro b hb
    filter_upwards with r
    exact hb.trans_le (by positivity)
  intro b hb
  obtain ⟨S,hs,ha⟩ := exists_small_avoidance hb
  have hl := (h S hs).add ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop (S.card:ℝ))
  rw [add_zero] at hl
  filter_upwards [hl.eventually_lt_const ha] with r hr
  refine lt_of_le_of_lt ?_ hr
  rw [← add_div, ← Nat.cast_add]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (twinCount_le_survivors r hs)) (by positivity)

theorem conditional_rate_of_estimates (hp : PrimeScaling) (h : CircleEstimates)
    (hf : FixedResidues) : QuarterRate conditionalMissFraction :=
  conditionalMiss_rate (pairDensity_of_estimates hp h) (sparseTwins_of_residues hf)

end Multisets
