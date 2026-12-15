import TupleTransfer.FoldedCount

/-!
# Finite bounds from complete and partial periods

After conditioning on 2 and 3, a block of primorial(v)/6 slots
can contain at most the ordinary number of twin starts in one
primorial period. A partial period depends on the step.
-/

open Finset BitstringSieve

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {x u v w y i j k n m h p q d a b t L M : ℕ}

theorem rhoTwo_period (hv : v ≤ u) (hb : 6*b = primorial v)
    (hd : d.Coprime (primorial v)) (hl : L ≤ b) :
    rhoTwo u (6*d) L ≤ candidateCount (primorial v) {0,2} := by
  refine le_trans (rhoTwo_mono hv hl) ?_
  refine rhoTwo_le fun a => ?_
  apply card_le_card_of_injOn (fun j => (a+6*d*j) % primorial v)
  · intro j hj
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (primorial_pos _)),
      (candidate_period (Nat.mod_modEq _ _)).mpr (mem_filter.mp hj).2⟩
  intro i hi j hj he
  have hl' : a+6*d*i ≡ a+6*d*j [MOD primorial v] := he
  have hh := Nat.ModEq.add_left_cancel' a hl'
  rw [show 6*d*i = d*(6*i) by ring,show 6*d*j = d*(6*j) by ring] at hh
  have hg := Nat.ModEq.cancel_left_of_coprime hd.symm.gcd_eq_one hh
  rw [← hb] at hg
  have he' : i%b = j%b := Nat.ModEq.mul_left_cancel' (by decide : 6 ≠ 0) hg
  rwa [Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hi).1),
    Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hj).1)] at he'

theorem rhoTwo_wheel (hv : v ≤ u) (hb : 6*b = primorial v)
    (hd : d.Coprime (primorial v)) (L : ℕ) :
    let C := candidateCount (primorial v) {0,2}
    rhoTwo u (6*d) L ≤ L/b * C + min (L%b) C := by
  have hp : 0 < b := by have := primorial_pos v; omega
  refine (rhoTwo_blocks u (6*d) L b).trans ?_
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (rhoTwo_period hv hb hd le_rfl))
    (le_min (rhoTwo_length _ _ _) (rhoTwo_period hv hb hd (Nat.mod_lt _ hp).le))

theorem rhoTwo_five (hu : 5 ≤ u) (hd : d.Coprime 30) (L : ℕ) :
    rhoTwo u (6*d) L ≤ L/5*3 + min (L%5) 3 := by
  have hv : primorial 5 = 30 := prm_three ▸ primorial_prm_three
  have hc : candidateCount 30 {0,2} = 3 := by decide +kernel
  simpa only [hv,hc] using rhoTwo_wheel hu (b := 5) (by rw [hv]) (by rwa [hv]) L (d := d)

theorem rhoTwo_seven (hu : 7 ≤ u) (hd : d.Coprime 210) (L : ℕ) :
    rhoTwo u (6*d) L ≤ L/35*15 + min (L%35) 15 := by
  have hv : primorial 7 = 210 := by decide +kernel
  have hc : candidateCount 210 {0,2} = 15 := by decide +kernel
  simpa only [hv,hc] using rhoTwo_wheel hu (b := 35) (by rw [hv]) (by rwa [hv]) L (d := d)

theorem three_slots (hu : 5 ≤ u) (hd : d%5 = 1 ∨ d%5 = 4) :
    rhoTwo u (6*d) 3 ≤ 2 := by
  refine rhoTwo_le fun a => ?_
  by_contra! h
  have he : twinWindow u (6*d) 3 a = range 3 :=
    eq_of_subset_of_card_le (filter_subset _ _) (by rw [card_range]; omega)
  have hh (i : ℕ) (hi : i < 3) : (a+6*d*i)%5 ≠ 0 ∧ (a+6*d*i+2)%5 ≠ 0 := by
    have hm : i ∈ twinWindow u (6*d) 3 a := he.symm ▸ mem_range.mpr hi
    have hs := (mem_filter.mp hm).2
    have hp := coprime_primorial_iff.mp (hs 0 (by simp)) 5 Nat.prime_five hu
    have hq := coprime_primorial_iff.mp (hs 2 (by simp)) 5 Nat.prime_five hu
    simp only [Nat.dvd_iff_mod_eq_zero,add_zero] at hp hq
    exact ⟨hp,hq⟩
  have hx (i : ℕ) (hi : i < 3) : (a%5+6*(d%5)*i)%5 ≠ 0 ∧ (a%5+6*(d%5)*i+2)%5 ≠ 0 := by
    have hg := (Nat.mod_modEq a 5).add (((Nat.mod_modEq d 5).mul_left 6).mul_right i)
    exact ⟨fun h => (hh i hi).1 (Eq.trans (Eq.symm hg) h),
      fun h => (hh i hi).2 (Eq.trans (Eq.symm (hg.add_right 2)) h)⟩
  have h₀ := hx 0 (by decide)
  have h₁ := hx 1 (by decide)
  have h₂ := hx 2 (by decide)
  have ha := Nat.mod_lt a (by decide : 0 < 5)
  generalize a%5 = b at ha h₀ h₁ h₂
  rcases hd with hd|hd <;> interval_cases b <;> norm_num [hd] at h₀ h₁ h₂

end
end TupleTransfer.Lower.Collision
