import TupleTransfer.RhoTwo

/-!
# Reflecting the two orientations into one progression

Use a multiple of the primorial as origin so all coordinates can
be natural numbers. The reflected coordinate of n is origin-n-2.
The two orientations occupy disjoint sides of the origin.
-/

open Finset BitstringSieve

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {x u v w y i j k n m h p q d a b t L M : ℕ}

def oppositeHits (p q n : ℕ) :=
  (p ∣ n ∧ q ∣ n+2) ∨ (p ∣ n+2 ∧ q ∣ n)

instance (p q : ℕ) : DecidablePred (oppositeHits p q) :=
  fun _ => by unfold oppositeHits; infer_instance

def origin (x u : ℕ) := (x+2) * primorial u

def foldStart (x u p n : ℕ) :=
  if p ∣ n then origin x u + n else origin x u - (n+2)

theorem origin_ge (x u : ℕ) : x+2 ≤ origin x u := by
  simpa only [mul_one] using Nat.mul_le_mul_left (x+2) (show 1 ≤ primorial u from primorial_pos u)

theorem fold_range (hn : n ≤ x) (u p : ℕ) :
    origin x u - (x+2) ≤ foldStart x u p n ∧ foldStart x u p n ≤ origin x u + x := by
  unfold foldStart
  split <;> omega

theorem fold_injective (hn : n ≤ x) (hm : m ≤ x) (he : foldStart x u p n = foldStart x u p m) :
    n = m := by
  have := origin_ge x u
  unfold foldStart at he
  split_ifs at he <;> omega

theorem fold_candidate (hn : n ≤ x) (hs : Candidate (primorial u) {0,2} n) (p : ℕ) :
    Candidate (primorial u) {0,2} (foldStart x u p n) := by
  have hb := origin_ge x u
  have hz : primorial u ∣ origin x u := dvd_mul_left _ _
  rw [foldStart]
  split
  · have he : origin x u + n ≡ n [MOD primorial u] := by
      simpa only [zero_add] using hz.modEq_zero_nat.add_right n
    exact (candidate_period he).mpr hs
  intro h hh
  have hh' : 2-h ∈ ({0,2} : Finset ℕ) := by
    simp only [mem_insert,mem_singleton] at hh ⊢
    omega
  apply coprime_primorial_iff.mpr
  intro r hr hu hd
  refine coprime_primorial_iff.mp (hs _ hh') r hr hu ?_
  have hi := ((prime_dvd_primorial_iff hr).mpr hu).trans hz
  have he : origin x u = (origin x u - (n+2) + h) + (n+(2-h)) := by
    simp only [mem_insert,mem_singleton] at hh
    omega
  exact (Nat.dvd_add_iff_right hd).mpr (by rw [← he]; exact hi)

theorem fold_residues (hn : n ≤ x) (hp : 2 < p) (ht : oppositeHits p q n) (u : ℕ) :
    foldStart x u p n ≡ origin x u [MOD p] ∧
    foldStart x u p n + 2 ≡ origin x u [MOD q] := by
  have hb := origin_ge x u
  rcases ht with ⟨hl,hr⟩|⟨hl,hr⟩
  · rw [foldStart,if_pos hl,add_assoc]
    exact ⟨by simpa using hl.modEq_zero_nat.add_left (origin x u),
      by simpa using hr.modEq_zero_nat.add_left (origin x u)⟩
  have he : ¬ p ∣ n := fun h =>
    (not_le.mpr hp) (Nat.le_of_dvd (by decide : 0 < 2) ((Nat.dvd_add_iff_right h).mpr hl))
  rw [foldStart,if_neg he,Nat.modEq_iff_dvd' (by omega),Nat.modEq_iff_dvd' (by omega),
    show origin x u - (origin x u - (n+2)) = n+2 by omega,
    show origin x u - (origin x u - (n+2)+2) = n by omega]
  exact ⟨hl,hr⟩

theorem twin_six (hu : 3 ≤ u) (hs : Candidate (primorial u) {0,2} n) :
    n ≡ 5 [MOD 6] := by
  have h₂ := coprime_primorial_iff.mp (hs 0 (by simp)) 2 Nat.prime_two (by omega)
  have h₃ := coprime_primorial_iff.mp (hs 0 (by simp)) 3 Nat.prime_three hu
  have h₄ := coprime_primorial_iff.mp (hs 2 (by simp)) 3 Nat.prime_three hu
  apply (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 2 3)).mp
  constructor
  · unfold Nat.ModEq
    omega
  · have hh : n%3 ≠ 1 := by
      intro he
      apply h₄
      rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,he]
    unfold Nat.ModEq
    omega

theorem common_class (hp : 2 < p) (hc : p.Coprime q)
    (hn : n ≤ x) (hm : m ≤ x) (ht : oppositeHits p q n) (ht' : oppositeHits p q m) (u : ℕ) :
    foldStart x u p n ≡ foldStart x u p m [MOD p*q] := by
  obtain ⟨ha,hb⟩ := fold_residues hn hp ht u
  obtain ⟨ha',hb'⟩ := fold_residues hm hp ht' u
  exact (Nat.modEq_and_modEq_iff_modEq_mul hc).mp
    ⟨ha.trans ha'.symm, Nat.ModEq.add_right_cancel' 2 (hb.trans hb'.symm)⟩

end
end TupleTransfer.Lower.Collision
