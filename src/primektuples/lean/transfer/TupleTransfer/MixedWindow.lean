import TupleTransfer.MixedEstimate
import TupleTransfer.TwinScale

/-!
# Reflected bounds for the mixed cells of the signed test

The identification with the filtered cell uses the large-product
hypothesis. The geometric bound on opposite orientations holds
without any product restriction.
-/

open Filter Topology Real
open Finset BitstringSieve

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {x u v w y i j k n m h p q d a b t L M : ℕ}

theorem above_sieve (hi : i ∈ stages u y) : u < trial i :=
  (Depth.cutoff_spec u).trans_le (prm_strictMono.monotone (Nat.succ_le_succ (mem_Ico.mp hi).1))

theorem one_member (hp : 2 < p) (h : p ∣ n) (h' : p ∣ n+2) : False :=
  (not_le.mpr hp) (Nat.le_of_dvd (by decide : 0 < 2) ((Nat.dvd_add_right h).mp h'))

def mixedTwins (x u y i j : ℕ) :=
  (cell {0,2} x u y i j).filter fun n => ¬ omitTogether {0,2} x u i j n

theorem mixed_eq (hu : 3 ≤ u) (hi : i ∈ stages u y) (hj : j ∈ stages u y)
    (ht : largeProduct {0,2} x u i j) :
    mixedTwins x u y i j = mixedStarts x u (trial i) (trial j) := by
  have hp : 2 < trial i := by have := above_sieve hi; omega
  have hq : 2 < trial j := by have := above_sieve hj; omega
  ext n
  constructor
  · intro hn
    obtain ⟨h,hh,g,hg,hne,hd,hf⟩ := mixed_only ht hn
    refine mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hn).1).1,?_⟩
    simp only [mem_insert,mem_singleton] at hh hg
    rcases hh with rfl|rfl <;> rcases hg with rfl|rfl <;> simp_all [oppositeHits]
  · intro hn
    obtain ⟨hs,ho⟩ := mem_filter.mp hn
    simp only [mixedTwins,cell,twoHits,obstructions,omitTogether,mem_filter,hi,hj,
      hs,true_and,exists_mem_insert,mem_singleton,exists_eq_left,add_zero]
    rcases ho with ⟨hl,hr⟩|⟨hl,hr⟩
    · exact ⟨⟨Or.inl hl,Or.inr hr⟩,fun h => h.2.elim
        (fun h => one_member hq h.2 hr) (fun h => one_member hp hl h.1)⟩
    · exact ⟨⟨Or.inr hl,Or.inl hr⟩,fun h => h.2.elim
        (fun h => one_member hp h.1 hl) (fun h => one_member hq hr h.2)⟩

theorem six_coprime (hu : 3 ≤ u) (hd : d.Coprime (primorial u)) : Nat.Coprime 6 d := by
  apply hd.symm.of_dvd_left
  exact (show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd
    ((prime_dvd_primorial_iff Nat.prime_two).mpr (by omega))
    ((prime_dvd_primorial_iff Nat.prime_three).mpr hu)

theorem mixed_capacity (hu : 3 ≤ u) (hp : 2 < p) (hc : p.Coprime q)
    (h₆ : Nat.Coprime 6 (p*q)) (hd : 0 < p*q) :
    let a := firstSlot x hc h₆
    let L := slotCount x (6*(p*q)) a
    (mixedStarts x u p q).card ≤ rhoTwo u (6*(p*q)) L ∧ L ≤ spanSlots x p q := by
  intro a L
  rw [folded_count hu hp hc h₆ hd]
  exact ⟨window_le _ _ _ _,slotCount_le _ _ hd⟩

theorem mixed_bound (hu : 3 ≤ u) (hi : i ∈ stages u y) (hj : j ∈ stages u y)
    (hne : j ≠ i) (ht : largeProduct {0,2} x u i j) :
    (mixedTwins x u y i j).card ≤
      rhoTwo u (6*(trial i*trial j)) (spanSlots x (trial i) (trial j)) := by
  have hg := Nat.coprime_mul_iff_left.mpr ⟨stage_coprime hi,stage_coprime hj⟩
  have hh := mixed_capacity (x := x) hu (by have := above_sieve hi; omega : 2 < trial i)
    (trial_coprime hne) (six_coprime hu hg) (mul_pos (prm_pos _) (prm_pos _))
  rw [mixed_eq hu hi hj ht]
  exact hh.1.trans (rhoTwo_mono le_rfl hh.2)

theorem span_le (hu : 3 ≤ u) (hd : 0 < p*q) (ht : x < p*q*(u+1)) :
    spanSlots x p q ≤ u := by
  rw [spanSlots,Nat.succ_le_iff,Nat.div_lt_iff_lt_mul (by positivity)]
  have hh := Nat.mul_le_mul_left (p*q) (show u+2 ≤ 3*u by omega)
  nlinarith

theorem mixed_log :
    ∀ᶠ L : ℕ in atTop, ∀ x u y i j : ℕ, 3 ≤ u → i ∈ stages u y → j ∈ stages u y →
      j ≠ i → largeProduct {0,2} x u i j → spanSlots x (trial i) (trial j) = L →
      ((mixedTwins x u y i j).card : ℝ) * log L ^ 2 ≤ 540 * mainTerm {0,2} 1 * L := by
  filter_upwards [rhoTwo_log] with L hh
  rintro x u y i j hu hi hj hne ht rfl
  have hl := span_le hu (p := trial i) (q := trial j) (mul_pos (prm_pos _) (prm_pos _))
    (lt_of_le_of_lt (Nat.le_add_right x _) ht)
  have hg := Nat.coprime_mul_iff_left.mpr ⟨stage_coprime hi,stage_coprime hj⟩
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (mixed_bound hu hi hj hne ht))
    (sq_nonneg _)).trans (hh _ _ hl ?_)
  exact coprime_primorial_iff.mpr fun r hr hw =>
    coprime_primorial_iff.mp hg r hr (hw.trans hl)

end
end TupleTransfer.Lower.Collision
