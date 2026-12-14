import Multisets.Residues

/-!
# Why an approximation cannot force the center

For primes t > 5 congruent to 2 modulo 3 the center is impossible.
The quantitative conclusion uses the fixed-modulus law only at 3.
-/

open Filter Topology Finset
open scoped Classical

namespace Multisets

noncomputable def twoModThree (r : ℕ) :=
  (rowPrimes r \ survivors r {3}) \ range 6

/-- Both primes are in the forbidden residue class, but a close shift exists. -/
noncomputable def nearWithoutCenter (ε : ℝ) (r : ℕ) :=
  (twoModThree r ×ˢ twoModThree r) \ uncovered (fun i => CloseShift (rowPrime i) ε) r

theorem twoModThree_not_twin {r t : ℕ} (ht : t ∈ twoModThree r) :
    t ∈ rowPrimes r ∧ 3 ∣ t-2 ∧ t ∉ twinEnds r := by
  obtain ⟨ht,hlarge⟩ := mem_sdiff.mp ht
  obtain ⟨hp,hs⟩ := mem_sdiff.mp ht
  have hd : 3 ∣ t-2 := by
    by_contra hn
    exact hs (mem_filter.mpr ⟨hp,by simpa using hn⟩)
  refine ⟨hp,hd,?_⟩
  intro h
  have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (mem_twinEnds.mp h).2.1).mp hd
  rw [mem_range] at hlarge
  omega

theorem nearWithoutCenter_spec {ε : ℝ} {r : ℕ} {st : PrimePair}
    (h : st ∈ nearWithoutCenter ε r) :
    CloseShift (rowPrime r) ε st ∧
    ¬ (∃ b ∈ rowPrimes r, ∃ c ∈ rowPrimes r, st.1 * st.2 = 2*st.1 + b*c) ∧
    ¬ (∃ b ∈ rowPrimes r, ∃ c ∈ rowPrimes r, st.1 * st.2 = 2*st.2 + b*c) := by
  obtain ⟨hp,hbad⟩ := mem_sdiff.mp h
  obtain ⟨hs,ht⟩ := mem_product.mp hp
  obtain ⟨ps,_,ns⟩ := twoModThree_not_twin hs
  obtain ⟨pt,_,nt⟩ := twoModThree_not_twin ht
  refine ⟨?_,fun h => nt ((center_iff ps pt).mp h),?_⟩
  · by_contra hn
    exact hbad (mem_filter.mpr ⟨mem_product.mpr ⟨ps,pt⟩,Or.inr hn⟩)
  · rw [mul_comm st.1 st.2]
    exact fun h => ns ((center_iff pt ps).mp h)

private theorem twoModThree_limit (h : FixedResidues) :
    Tendsto (fun r => ((twoModThree r).card : ℝ)/r) atTop (𝓝 (1/2)) := by
  have h3 := h {3} (by simp [OddModuli,Nat.prime_three])
  have he : avoidance {3} = 1/2 := by norm_num [avoidance]
  rw [he] at h3
  have hu := (tendsto_const_nhds (x := (1:ℝ))).sub h3
  rw [show (1:ℝ)-1/2 = 1/2 by norm_num] at hu
  let S (r : ℕ) := rowPrimes r \ survivors r {3}
  have hs : Tendsto (fun r => ((S r).card : ℝ)/r) atTop (𝓝 (1/2)) := by
    refine hu.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with r hr
    have hc : (S r).card + (survivors r {3}).card = r :=
      (card_sdiff_add_card_eq_card (filter_subset _ _)).trans (card_rowPrimes hr)
    rw [sub_eq_iff_eq_add, ← add_div, ← Nat.cast_add, hc, div_self (by positivity : (r:ℝ) ≠ 0)]
  have hl := hs.sub ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 6)
  rw [sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hs ?_ ?_
  · filter_upwards with r
    rw [← sub_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [sub_le_iff_le_add]
    have hc : (S r).card ≤ (twoModThree r).card + 6 := by
      have he := card_sdiff_add_card_inter (S r) (range 6)
      have hi := card_le_card (inter_subset_right (s₁ := S r) (s₂ := range 6))
      rw [card_range] at hi
      change _ ≤ (S r \ range 6).card + 6
      omega
    exact_mod_cast hc
  filter_upwards with r
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card sdiff_subset)) (by positivity)

/-- Over the whole row, one quarter of ordered prime pairs belong to this
particular family of approximations for which neither center works. -/
theorem nearWithoutCenter_limit (hp : PrimeScaling) (h : CircleEstimates) (hf : FixedResidues)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun r => ((nearWithoutCenter ε r).card : ℝ)/(r:ℝ)^2) atTop (𝓝 (1/4)) := by
  have hu := (twoModThree_limit hf).pow 2
  rw [show ((1:ℝ)/2)^2 = 1/4 by norm_num] at hu
  have hl := hu.sub (closeShift_density hp h hε)
  rw [sub_zero] at hl
  let S (r : ℕ) := twoModThree r ×ˢ twoModThree r
  let T (r : ℕ) := uncovered (fun i => CloseShift (rowPrime i) ε) r
  have he (r : ℕ) : (S r).card = (twoModThree r).card^2 := by unfold S; rw [card_product,sq]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards with r
    rw [div_pow, ← sub_div, ← Nat.cast_pow, ← he]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [sub_le_iff_le_add, ← Nat.cast_add, Nat.cast_le]
    exact (card_sdiff_add_card_inter (S r) (T r)).ge.trans
      (Nat.add_le_add_left (card_le_card inter_subset_right) _)
  filter_upwards with r
  rw [div_pow, ← Nat.cast_pow (twoModThree r).card, ← he]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card sdiff_subset)) (by positivity)

end Multisets
