import TupleTransfer.MixedSlots

/-!
# Exact mixed counts from one short progression

The least nonnegative solution of the three congruences gives
both the phase and the exact length, including empty windows.
-/

open Finset BitstringSieve

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {x u v w y i j k n m h p q d a b t L M : ℕ}

def firstSlot (x : ℕ) (hc : p.Coprime q) (h₆ : Nat.Coprime 6 (p*q)) : ℕ :=
  Nat.chineseRemainder h₆ (x+1) (Nat.chineseRemainder hc (x+2) x)

def slotCount (x d a : ℕ) := (2*x+2+d-a)/d

theorem slotCount_iff (ha : a < d) :
    k < slotCount x d a ↔ a+d*k ≤ 2*x+2 := by
  rw [slotCount,← Nat.succ_le_iff,Nat.le_div_iff_mul_le (by omega : 0 < d),
    Nat.succ_mul,Nat.mul_comm k d]
  omega

theorem firstSlot_lt (x : ℕ) (hc : p.Coprime q) (h₆ : Nat.Coprime 6 (p*q)) (hd : 0 < p*q) :
    firstSlot x hc h₆ < 6*(p*q) :=
  Nat.chineseRemainder_lt_mul _ _ _ (by decide) hd.ne'

theorem slot_six (hu : 3 ≤ u) (hs : Candidate (primorial u) {0,2} (pad x u+t)) :
    t ≡ x+1 [MOD 6] := by
  have hd : 6 ∣ origin x u := by
    refine dvd_mul_of_dvd_right ?_ _
    exact (show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd
      ((prime_dvd_primorial_iff Nat.prime_two).mpr (by omega))
      ((prime_dvd_primorial_iff Nat.prime_three).mpr hu)
  have he := pad_add x u
  have hh := twin_six hu hs
  unfold Nat.ModEq at hh ⊢
  omega

theorem firstSlot_iff (hu : 3 ≤ u) (hc : p.Coprime q) (h₆ : Nat.Coprime 6 (p*q))
    (hs : Candidate (primorial u) {0,2} (pad x u+t)) :
    t ≡ firstSlot x hc h₆ [MOD 6*(p*q)] ↔ t ≡ x+2 [MOD p] ∧ t ≡ x [MOD q] := by
  constructor
  · intro ht
    have hh := ((Nat.modEq_and_modEq_iff_modEq_mul h₆).mpr ht).2
    have hg := hh.trans (Nat.chineseRemainder h₆ (x+1) (Nat.chineseRemainder hc (x+2) x)).prop.2
    obtain ⟨hl,hr⟩ := (Nat.modEq_and_modEq_iff_modEq_mul hc).mpr hg
    exact ⟨hl.trans (Nat.chineseRemainder hc (x+2) x).prop.1,
      hr.trans (Nat.chineseRemainder hc (x+2) x).prop.2⟩
  · exact fun h => Nat.chineseRemainder_modEq_unique h₆ (slot_six hu hs)
      (Nat.chineseRemainder_modEq_unique hc h.1 h.2)

theorem slots_image (hp : 2 < p) (ha : a < d)
    (he : ∀ t, Candidate (primorial u) {0,2} (pad x u+t) →
      (t ≡ a [MOD d] ↔ t ≡ x+2 [MOD p] ∧ t ≡ x [MOD q])) :
    (mixedStarts x u p q).image (slot x p) =
      (twinWindow u d (slotCount x d a) (pad x u+a)).image (fun j => a+d*j) := by
  ext t
  rw [mem_image,mem_image]
  constructor
  · rintro ⟨n,hn,rfl⟩
    obtain ⟨ht,h₁,h₂,hs⟩ := slot_forward hp hn
    have hm : slot x p n % d = a :=
      Eq.trans ((he _ hs).mpr ⟨h₁,h₂⟩) (Nat.mod_eq_of_lt ha)
    have hh := Nat.mod_add_div (slot x p n) d
    rw [hm] at hh
    refine ⟨slot x p n / d,mem_filter.mpr ⟨mem_range.mpr ((slotCount_iff ha).mpr ?_),?_⟩,hh⟩
    · rwa [hh]
    · rwa [add_assoc,hh]
  · rintro ⟨j,hj,rfl⟩
    obtain ⟨hl,hs⟩ := mem_filter.mp hj
    rw [add_assoc] at hs
    have hm : a+d*j ≡ a [MOD d] := by
      simpa using (dvd_mul_right d j).modEq_zero_nat.add_left a
    obtain ⟨h₁,h₂⟩ := (he _ hs).mp hm
    exact mem_image.mp (slot_reverse hp ((slotCount_iff ha).mp (mem_range.mp hl)) h₁ h₂ hs)

theorem folded_count (hu : 3 ≤ u) (hp : 2 < p) (hc : p.Coprime q)
    (h₆ : Nat.Coprime 6 (p*q)) (hd : 0 < p*q) :
    let a := firstSlot x hc h₆
    (mixedStarts x u p q).card =
      (twinWindow u (6*(p*q)) (slotCount x (6*(p*q)) a) (pad x u+a)).card := by
  intro a
  have ht := firstSlot_lt x hc h₆ hd
  rw [← card_image_of_injOn (slot_inj x u p q),
    slots_image hp ht (fun _ hs => firstSlot_iff hu hc h₆ hs)]
  exact card_image_of_injective _ fun _ _ he =>
    Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 6*(p*q)) (Nat.add_left_cancel he)

def spanSlots (x p q : ℕ) := (x+1)/(3*(p*q)) + 1

theorem slotCount_le (x a : ℕ) (hd : 0 < p*q) :
    slotCount x (6*(p*q)) a ≤ spanSlots x p q := by
  have hh := Nat.div_mul_le_self (2*x+2+6*(p*q)-a) (6*(p*q))
  rw [← slotCount,Nat.mul_comm] at hh
  rw [spanSlots]
  by_contra! h
  have ht := Nat.lt_mul_div_succ (x+1) (by positivity : 0 < 3*(p*q))
  have hg := Nat.mul_le_mul_left (6*(p*q)) h
  rw [Nat.mul_succ] at hg
  nlinarith [Nat.sub_le (2*x+2+6*(p*q)) a]

end
end TupleTransfer.Lower.Collision
