import TupleTransfer.Progressions

/-!
# Empirical frequencies and their exact interaction terms

The sample space is a finite set of possible starts. Replace each
prime indicator by its mean on that set. Terms involving exactly one
centered indicator vanish, even for empty sets and repeated residues.
-/

open Filter Topology Finset
open scoped Classical

namespace TupleTransfer

noncomputable section

def freq (s : Finset ℕ) (h : ℕ) := (∑ n ∈ s, primeBit h n) / (s.card:ℝ)

def independent (H s : Finset ℕ) := (s.card:ℝ) * ∏ h ∈ H, freq s h

def deviation (s : Finset ℕ) (h n : ℕ) := primeBit h n - freq s h

def moment (s T : Finset ℕ) := ∑ n ∈ s, ∏ h ∈ T, deviation s h n

/-- All interactions of order at least two, with their original signs. -/
def interaction (H s : Finset ℕ) :=
  ∑ T ∈ H.powerset.filter (fun T => 2 ≤ T.card),
    moment s T * ∏ h ∈ H \ T, freq s h

theorem freq_total (s : Finset ℕ) (h : ℕ) :
    (s.card:ℝ) * freq s h = ∑ n ∈ s, primeBit h n := by
  by_cases hs : s = ∅
  · simp [hs]
  exact mul_div_cancel₀ _ (by exact_mod_cast card_ne_zero.mpr (nonempty_iff_ne_empty.mpr hs))

theorem moment_single (s : Finset ℕ) (h : ℕ) : moment s {h} = 0 := by
  simp only [moment,prod_singleton,deviation,sum_sub_distrib,sum_const,nsmul_eq_mul,
    freq_total,sub_self]

theorem anchored (H s : Finset ℕ) {j : ℕ} (hj : j ∈ H) :
    (∑ n ∈ s, primeBit j n * ∏ h ∈ H.erase j, freq s h) = independent H s := by
  rw [← sum_mul,← freq_total,independent,mul_assoc,mul_prod_erase _ _ hj]

theorem expand_cell (H s : Finset ℕ) :
    (∑ n ∈ s, ∏ h ∈ H, primeBit h n) = independent H s + interaction H s := by
  have he (n : ℕ) :
      ∏ h ∈ H, primeBit h n =
      ∑ T ∈ H.powerset, (∏ h ∈ T, deviation s h n) * ∏ h ∈ H \ T, freq s h := by
    rw [← prod_add]
    simp [deviation]
  simp_rw [he]
  rw [sum_comm]
  simp_rw [← sum_mul]
  let g (T : Finset ℕ) := moment s T * ∏ h ∈ H \ T, freq s h
  change ∑ T ∈ H.powerset, g T = _
  rw [← sum_filter_add_sum_filter_not H.powerset (fun T => 2 ≤ T.card) g,add_comm]
  congr 1
  rw [sum_eq_single_of_mem ∅ (by simp)]
  · simp [g,moment,independent]
  intro T ht hn
  have hl := (mem_filter.mp ht).2
  have hp := card_pos.mpr (nonempty_iff_ne_empty.mpr hn)
  obtain ⟨j,rfl⟩ := card_eq_one.mp (show T.card = 1 by omega)
  simp [g,moment_single]

theorem interaction_small {H : Finset ℕ} (hk : H.card ≤ 1) (s : Finset ℕ) :
    interaction H s = 0 := by
  apply sum_eq_zero
  intro T ht
  have h := (mem_filter.mp ht).2
  have := card_le_card (mem_powerset.mp (mem_filter.mp ht).1)
  omega

/-- For two offsets the only interaction is the unnormalized covariance. -/
theorem interaction_pair {a b : ℕ} (hab : a ≠ b) (s : Finset ℕ) :
    interaction {a,b} s = ∑ n ∈ s, deviation s a n * deviation s b n := by
  unfold interaction
  have hcard : ({a,b} : Finset ℕ).card = 2 := by simp [hab]
  rw [sum_eq_single_of_mem {a,b} (mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),hcard.ge⟩)]
  · simp [moment,hab]
  intro T ht hn
  obtain ⟨hs,hk⟩ := mem_filter.mp ht
  exact False.elim (hn (eq_of_subset_of_card_le (mem_powerset.mp hs) (by omega)))

end
end TupleTransfer
