import TupleTransfer.ReflectTwins
import TupleTransfer.Sifted

/-!
# Exact image of a mixed intersection

Slot x+2+n represents the orientation p | n and q | n+2.
Slot x-n represents the other orientation. The only omitted slot
between the two halves is x+1, which fails the congruence at p.
-/

open Finset BitstringSieve

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {x u v w y i j k n m h p q d a b t L M : ℕ}

def mixedStarts (x u p q : ℕ) :=
  (sifted {0,2} u x).filter (oppositeHits p q)

def pad (x u : ℕ) := origin x u - (x+2)
def slot (x p n : ℕ) := if p ∣ n then x+2+n else x-n

theorem pad_add (x u : ℕ) : pad x u + (x+2) = origin x u :=
  Nat.sub_add_cancel (origin_ge _ _)

theorem slot_fold (hn : n ≤ x) (u p : ℕ) :
    pad x u + slot x p n = foldStart x u p n := by
  have hh := pad_add x u
  unfold slot foldStart
  split <;> omega

theorem slot_inj (x u p q : ℕ) : Set.InjOn (slot x p) (↑(mixedStarts x u p q) : Set ℕ) := by
  intro n hn m hm he
  have hl := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp (mem_filter.mp hn).1).1)
  have hr := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp (mem_filter.mp hm).1).1)
  exact fold_injective (u := u) (p := p) hl hr (by rw [← slot_fold hl,← slot_fold hr,he])

theorem slot_forward (hp : 2 < p) (hn : n ∈ mixedStarts x u p q) :
    slot x p n ≤ 2*x+2 ∧ slot x p n ≡ x+2 [MOD p] ∧ slot x p n ≡ x [MOD q] ∧
    Candidate (primorial u) {0,2} (pad x u + slot x p n) := by
  obtain ⟨hs,ht⟩ := mem_filter.mp hn
  obtain ⟨hl,ha⟩ := mem_filter.mp hs
  have hb := Nat.le_of_lt_succ (mem_range.mp hl)
  obtain ⟨h₁,h₂⟩ := fold_residues hb hp ht u
  have he := slot_fold hb u p
  have hh := pad_add x u
  refine ⟨?_,?_,?_,he.symm ▸ fold_candidate hb ha p⟩
  · have := (fold_range hb u p).2
    omega
  · exact Nat.ModEq.add_left_cancel' (pad x u) (by rw [he,hh]; exact h₁)
  · apply Nat.ModEq.add_left_cancel' (pad x u)
    apply Nat.ModEq.add_right_cancel' 2
    rw [he,add_assoc (pad x u) x,hh]
    exact h₂

theorem slot_reverse (hp : 2 < p) (ht : t ≤ 2*x+2) (ha : t ≡ x+2 [MOD p])
    (hb : t ≡ x [MOD q]) (hs : Candidate (primorial u) {0,2} (pad x u + t)) :
    t ∈ (mixedStarts x u p q).image (slot x p) := by
  have hh := pad_add x u
  have hz : primorial u ∣ origin x u := dvd_mul_left _ _
  by_cases hl : x+2 ≤ t
  · let n := t-(x+2)
    have he : x+2+n = t := Nat.add_sub_of_le hl
    have h₁ : p ∣ n := (Nat.modEq_iff_dvd' hl).mp ha.symm
    have h₂ : q ∣ n+2 := by
      rw [show n+2 = t-x by omega]
      exact (Nat.modEq_iff_dvd' (by omega : x ≤ t)).mp hb.symm
    have hc : Candidate (primorial u) {0,2} n := by
      have her : pad x u + t ≡ n [MOD primorial u] := by
        rw [← he,← add_assoc,hh]
        simpa using hz.modEq_zero_nat.add_right n
      exact (candidate_period her).mp hs
    exact mem_image.mpr ⟨n, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),hc⟩,
      Or.inl ⟨h₁,h₂⟩⟩,by rw [slot,if_pos h₁,he]⟩
  have h₁ := (Nat.modEq_iff_dvd' (by omega : t ≤ x+2)).mp ha
  have ht' : t ≤ x := by
    by_contra! h
    rw [show x+2-t = 1 by omega] at h₁
    exact (by omega : p ≠ 1) (Nat.eq_one_of_dvd_one h₁)
  let n := x-t
  have he : n+t = x := Nat.sub_add_cancel ht'
  have h₂ : q ∣ n := (Nat.modEq_iff_dvd' ht').mp hb
  have h₃ : p ∣ n+2 := by rwa [show n+2 = x+2-t by omega]
  have h₄ : ¬ p ∣ n := fun h =>
    (not_le.mpr hp) (Nat.le_of_dvd (by decide : 0 < 2) ((Nat.dvd_add_iff_right h).mpr h₃))
  have hc : Candidate (primorial u) {0,2} n := by
    intro h hm
    simp only [mem_insert,mem_singleton] at hm
    have hg : 2-h ∈ ({0,2} : Finset ℕ) := by simp only [mem_insert,mem_singleton]; omega
    refine coprime_primorial_iff.mpr fun r hr hu hd => ?_
    have hi := ((prime_dvd_primorial_iff hr).mpr hu).trans hz
    refine coprime_primorial_iff.mp (hs _ hg) r hr hu ((Nat.dvd_add_iff_right hd).mpr ?_)
    rw [show n+h+(pad x u+t+(2-h)) = origin x u by omega]
    exact hi
  exact mem_image.mpr ⟨n,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),hc⟩,
    Or.inr ⟨h₃,h₂⟩⟩,by rw [slot,if_neg h₄]; omega⟩

end
end TupleTransfer.Lower.Collision
