import BitstringSieve.Main

/-!
See PROPER_PRODUCTS.md. Separate small products and terms with
one exceptional divisor, without losing or duplicating a term.
The analytic estimates for the regions are external.
-/
open Finset
namespace BitstringSieve.ProperProducts

variable {ι : Type*} [DecidableEq ι] {I : Finset ι}
    {d : ι → ℕ} {R Q : ℕ}

def rest (I : Finset ι) (d : ι → ℕ) (i : ι) := ∏ j ∈ I.erase i, d j

theorem member_le {i j : ι} (hd : ∀ l ∈ I, 1 ≤ d l)
    (hj : j ∈ I) (hne : j ≠ i) : d j ≤ rest I d i := by
  have hm : j ∈ I.erase i := mem_erase.mpr ⟨hne, hj⟩
  have h : 0 < ∏ l ∈ (I.erase i).erase j, d l :=
    prod_pos fun l hl => hd l (mem_of_mem_erase (mem_of_mem_erase hl))
  unfold rest
  rw [← mul_prod_erase _ d hm]
  exact Nat.le_mul_of_pos_right (d j) h

/-- Two exceptions can occur together only inside the small region. -/
theorem overlap {i j : ι} (hd : ∀ l ∈ I, 1 ≤ d l)
    (hi : i ∈ I) (hne : i ≠ j) (hR : R*R ≤ Q)
    (h₁ : rest I d i ≤ R) (h₂ : rest I d j ≤ R) : (∏ l ∈ I, d l) ≤ Q := by
  rw [← mul_prod_erase _ d hi]
  exact (Nat.mul_le_mul ((member_le hd hi hne).trans h₂) h₁).trans hR

def remaining (I : Finset ι) (d : ι → ℕ) (R Q : ℕ) : Prop :=
  Q < (∏ l ∈ I, d l) ∧ ∀ i ∈ I, R < rest I d i

noncomputable section
open scoped Classical

/-- The full term is the small term, the differences on the
single exceptions, and the remaining term. -/
theorem partition (hd : ∀ l ∈ I, 1 ≤ d l) (hR : R*R ≤ Q) (w : ℝ) :
    w = (if (∏ l ∈ I, d l) ≤ Q then w else 0) +
      (∑ i ∈ I, ((if rest I d i ≤ R then w else 0) -
        (if rest I d i ≤ R ∧ (∏ l ∈ I, d l) ≤ Q then w else 0))) +
      (if remaining I d R Q then w else 0) := by
  by_cases hs : (∏ l ∈ I, d l) ≤ Q
  · simp [hs, remaining, Nat.not_lt_of_ge hs]
  have hq := Nat.lt_of_not_ge hs
  by_cases he : ∀ i ∈ I, R < rest I d i
  · have hb : ∀ i ∈ I, ¬rest I d i ≤ R := fun i hi => Nat.not_le.mpr (he i hi)
    have hz : (∑ i ∈ I, if rest I d i ≤ R then w else 0) = 0 :=
      sum_eq_zero fun i hi => if_neg (hb i hi)
    have hrem : remaining I d R Q := ⟨hq,he⟩
    simp [hs, hrem, hz]
  have hn : ¬remaining I d R Q := fun h => he h.2
  push_neg at he
  obtain ⟨i, hi, h₁⟩ := he
  simp only [hs, hn, and_false, if_false, sub_zero, zero_add, add_zero]
  rw [sum_eq_single_of_mem i hi, if_pos h₁]
  exact fun j _ hne => if_neg (fun h₂ => hs (overlap hd hi hne.symm hR h₁ h₂))

theorem another {i : ι} (hi : i ∈ I) (hR : 1 ≤ R) (h : remaining I d R Q) :
    ∃ j ∈ I, j ≠ i ∧ 1 < d j := by
  by_contra! hno
  have hle : rest I d i ≤ 1 := by
    unfold rest
    have hu := Finset.prod_le_prod (s := I.erase i) (f := d) (g := fun _ => (1:ℕ))
      (fun _ _ => Nat.zero_le _)
      (fun j hj => hno j (mem_of_mem_erase hj) (mem_erase.mp hj).1)
    simpa using hu
  exact Nat.not_le.mpr (h.2 i hi) (hle.trans hR)

end
end BitstringSieve.ProperProducts
