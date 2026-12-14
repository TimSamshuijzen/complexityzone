import Multisets.DiagonalRates

/-!
# Weighted counts and actual prime triples

The coefficient is the sum of the weights in the note, before removing
a = t. The window supplied by the analytic argument can be a different
subinterval for each anchor s. The output counts all triples in the
larger window and does not depend on the bins.
-/

open Filter Topology Finset
open scoped Classical

namespace Multisets

abbrev PrimePair := ℕ × ℕ
abbrev PrimeTriple := ℕ × ℕ × ℕ

noncomputable def primesTo (x : ℝ) :=
  (range (⌊x⌋₊+1)).filter Nat.Prime

theorem mem_primesTo {n : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    n ∈ primesTo x ↔ n.Prime ∧ (n:ℝ) ≤ x := by
  simp only [primesTo, mem_filter, mem_range, Nat.lt_succ_iff, Nat.le_floor_iff hx, and_comm]

theorem primesTo_row (r : ℕ) : primesTo (rowPrime r) = rowPrimes r := by
  simp [primesTo, rowPrimes]

noncomputable def primeBand (x η : ℝ) :=
  (primesTo x).filter (fun p : ℕ => η*x ≤ p ∧ (p:ℝ) ≤ (1-η)*x)

noncomputable def primeBox (x η : ℝ) := primeBand x η ×ˢ primeBand x η

/-- All solutions, with b and c in the interior band of width parameter ρ. -/
noncomputable def triples (x ρ : ℝ) (st : PrimePair) :=
  (primesTo x ×ˢ primeBand x ρ ×ˢ primeBand x ρ).filter
    (fun q => st.1 * st.2 = 2*q.1 + q.2.1*q.2.2)

noncomputable def nearTriples (x ρ H : ℝ) (st : PrimePair) :=
  (triples x ρ st).filter fun q =>
    H ≤ (q.1:ℝ) - st.1 ∧ (q.1:ℝ) - st.1 ≤ 3*H ∧ q.1 ≠ st.2

/-- The window in the proof may depend on the anchor, but must be
contained in the output window. -/
def InWindow (I : ℕ → Set ℕ) (H : ℝ) : Prop :=
  ∀ s a : ℕ, a ∈ I s → H ≤ (a:ℝ) - s ∧ (a:ℝ) - s ≤ 3*H

noncomputable def tripleWeight (w : ℝ → ℝ) (x : ℝ) (q : PrimeTriple) : ℝ :=
  w (q.2.1 / x) * w (q.2.2 / x) *
    (Real.log q.1 * Real.log q.2.1 * Real.log q.2.2)

noncomputable def weightedCount (w : ℝ → ℝ) (x ρ : ℝ) (I : ℕ → Set ℕ) (st : PrimePair) :=
  ∑ q ∈ (triples x ρ st).filter (fun q => q.1 ∈ I st.1), tripleWeight w x q

variable {x η ρ H : ℝ} {st : PrimePair} {I : ℕ → Set ℕ} {w : ℝ → ℝ}

private theorem weight_le (hx : 1 < x) (hw : ∀ u, 0 ≤ w u ∧ w u ≤ 1)
    {q : PrimeTriple} (hq : q ∈ triples x ρ st) : tripleWeight w x q ≤ Real.log x ^ 3 := by
  have bounds {p : ℕ} (h : p ∈ primesTo x) : 0 ≤ Real.log p ∧ Real.log p ≤ Real.log x := by
    obtain ⟨hp,hle⟩ := (mem_primesTo (by linarith : 0 ≤ x)).mp h
    exact ⟨Real.log_nonneg (by exact_mod_cast hp.one_lt.le), Real.log_le_log
      (Nat.cast_pos.mpr hp.pos) hle⟩
  obtain ⟨ha,hbc⟩ := mem_product.mp (mem_filter.mp hq).1
  obtain ⟨hb,hc⟩ := mem_product.mp hbc
  obtain ⟨ha0,ha1⟩ := bounds ha
  obtain ⟨hb0,hb1⟩ := bounds (mem_filter.mp hb).1
  obtain ⟨hc0,hc1⟩ := bounds (mem_filter.mp hc).1
  have hw' : w (q.2.1 / x) * w (q.2.2 / x) ≤ 1 :=
    mul_le_one₀ (hw _).2 (hw _).1 (hw _).2
  have hl := Real.log_pos hx
  unfold tripleWeight
  rw [pow_succ, sq]
  exact (mul_le_of_le_one_left (by positivity) hw').trans
    (mul_le_mul (mul_le_mul ha1 hb1 hb0 hl.le) hc1 hc0 (by positivity))

/-- If the shift equals the other factor, one of b,c must equal t.
The at-most-two ordered possibilities are accounted for explicitly. -/
private theorem window_subset (hx : 1 < x) (ht : st.2.Prime) (hi : InWindow I H) :
    ((triples x ρ st).filter (fun q => q.1 ∈ I st.1)) ⊆
      insert (st.2,st.2,st.1-2) (insert (st.2,st.1-2,st.2) (nearTriples x ρ H st)) := by
  rintro ⟨a,b,c⟩ h
  obtain ⟨hq,ha⟩ := mem_filter.mp h
  by_cases hat : a = st.2
  · subst a
    obtain ⟨hm,he⟩ := mem_filter.mp hq
    obtain ⟨hb,hc⟩ := mem_product.mp (mem_product.mp hm).2
    have pb := ((mem_primesTo (by linarith : 0 ≤ x)).mp (mem_filter.mp hb).1).1
    have pc := ((mem_primesTo (by linarith : 0 ≤ x)).mp (mem_filter.mp hc).1).1
    change st.1 * st.2 = 2 * st.2 + b*c at he
    have hd : st.2 ∣ b*c := (Nat.dvd_add_right (dvd_mul_left st.2 2)).mp
      (he ▸ dvd_mul_left st.2 st.1)
    rcases ht.dvd_mul.mp hd with h | h
    · have hbt : st.2 = b := (Nat.prime_dvd_prime_iff_eq ht pb).mp h
      subst b
      rw [mul_comm st.2 c, ← add_mul] at he
      have := Nat.mul_right_cancel ht.pos he
      exact mem_insert.mpr (Or.inl (by simp [show st.1-2 = c by omega]))
    · have hct : st.2 = c := (Nat.prime_dvd_prime_iff_eq ht pc).mp h
      subst c
      rw [← add_mul] at he
      have := Nat.mul_right_cancel ht.pos he
      exact mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inl (by simp [show st.1-2 = b by omega]))))
  · have hh := hi st.1 a ha
    exact mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inr
      (mem_filter.mpr ⟨hq,hh.1,hh.2,hat⟩))))

theorem weightedCount_le (hx : 1 < x) (ht : st.2.Prime) (hi : InWindow I H)
    (hw : ∀ u, 0 ≤ w u ∧ w u ≤ 1) :
    weightedCount w x ρ I st ≤ ((nearTriples x ρ H st).card + 2 : ℝ) * Real.log x ^ 3 := by
  unfold weightedCount
  refine (sum_le_card_nsmul _ _ _ (fun q hq => weight_le hx hw (mem_filter.mp hq).1)).trans ?_
  rw [nsmul_eq_mul]
  have h := (card_le_card (window_subset (ρ := ρ) hx ht hi)).trans (card_insert_le _ _)
  have he := h.trans (Nat.add_le_add_right (card_insert_le _ _) 1)
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (Real.log_pos hx).le _)
  exact_mod_cast he

theorem offCenter_of_near {r : ℕ} (hh : 0 < H)
    (hne : (nearTriples (rowPrime r) ρ H st).Nonempty) : OffCenter r st.1 st.2 := by
  obtain ⟨⟨a,b,c⟩,hq⟩ := hne
  obtain ⟨hq,ha,_,hat⟩ := mem_filter.mp hq
  obtain ⟨hm,he⟩ := mem_filter.mp hq
  obtain ⟨hma,hbc⟩ := mem_product.mp hm
  obtain ⟨hb,hc⟩ := mem_product.mp hbc
  have has : a ≠ st.1 := by
    change H ≤ (a:ℝ) - st.1 at ha
    intro heq
    rw [heq, sub_self] at ha
    exact (not_le_of_gt hh) ha
  unfold OffCenter
  rw [← primesTo_row]
  exact ⟨a,hma,has,hat,b,(mem_filter.mp hb).1,c,(mem_filter.mp hc).1,he⟩

end Multisets
