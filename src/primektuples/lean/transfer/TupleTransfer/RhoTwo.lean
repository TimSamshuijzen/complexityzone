import BitstringSieve.Counting

/-!
# Maximum occupancy of a two-member window

The initial phase varies. The two members at position j are a+d*j
and a+d*j+2. Their forbidden classes at a prime are coupled by
the step d. One common phase is used for the entire window.
-/

open Finset BitstringSieve

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {x u v w y i j k n m h p q d a b t L M : ℕ}

def twinWindow (u d L a : ℕ) :=
  (range L).filter fun j => Candidate (primorial u) {0,2} (a + d*j)

def rhoTwo (u d L : ℕ) :=
  (range (primorial u)).sup fun a => (twinWindow u d L a).card

theorem candidate_period (he : a ≡ b [MOD primorial u]) :
    Candidate (primorial u) {0,2} a ↔ Candidate (primorial u) {0,2} b := by
  simp only [Candidate,coprime_primorial_iff]
  exact ⟨fun ha h hh r hr hv hd => ha h hh r hr hv
      (((he.add_right h).dvd_iff ((prime_dvd_primorial_iff hr).mpr hv)).mpr hd),
    fun hb h hh r hr hv hd => hb h hh r hr hv
      (((he.add_right h).dvd_iff ((prime_dvd_primorial_iff hr).mpr hv)).mp hd)⟩

theorem window_le (a u d L : ℕ) : (twinWindow u d L a).card ≤ rhoTwo u d L := by
  have he : twinWindow u d L a = twinWindow u d L (a % primorial u) := by
    unfold twinWindow
    exact filter_congr fun j _ => candidate_period ((Nat.mod_modEq _ _).symm.add_right _)
  rw [he]
  exact le_sup (f := fun b => (twinWindow u d L b).card)
    (mem_range.mpr (Nat.mod_lt _ (primorial_pos _)))

theorem rhoTwo_le (hh : ∀ a, (twinWindow u d L a).card ≤ b) : rhoTwo u d L ≤ b :=
  Finset.sup_le fun a _ => hh a

theorem rhoTwo_length (u d L : ℕ) : rhoTwo u d L ≤ L := by
  refine rhoTwo_le fun a => ?_
  exact (card_le_card (filter_subset _ _)).trans (card_range _).le

theorem rhoTwo_mono (hv : v ≤ u) (hl : L ≤ M) : rhoTwo u d L ≤ rhoTwo v d M := by
  refine rhoTwo_le fun a => le_trans ?_ (window_le a _ _ _)
  refine card_le_card fun j hj => ?_
  obtain ⟨hr,hs⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨range_mono hl hr,fun h hh => coprime_primorial_iff.mpr fun r hp hw =>
    coprime_primorial_iff.mp (hs h hh) r hp (hw.trans hv)⟩

theorem rhoTwo_subadd (u d L M : ℕ) : rhoTwo u d (L+M) ≤ rhoTwo u d L + rhoTwo u d M := by
  refine rhoTwo_le fun a => ?_
  have hs : twinWindow u d (L+M) a ⊆ twinWindow u d L a ∪
      (twinWindow u d M (a+d*L)).image (L+·) := by
    intro j hj
    obtain ⟨hr,hh⟩ := mem_filter.mp hj
    by_cases h : j < L
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr h,hh⟩)
    rw [mem_range] at hr
    refine mem_union_right _ (mem_image.mpr ⟨j-L,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,
      by omega⟩)
    rw [add_assoc,← Nat.left_distrib,Nat.add_sub_of_le (by omega : L ≤ j)]
    exact hh
  exact (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add (window_le _ _ _ _) (card_image_le.trans (window_le _ _ _ _))))

theorem rhoTwo_blocks (u d L b : ℕ) :
    rhoTwo u d L ≤ L / b * rhoTwo u d b + rhoTwo u d (L % b) := by
  have hh (k : ℕ) : rhoTwo u d (k*b) ≤ k * rhoTwo u d b := by
    induction k with
    | zero => simpa only [zero_mul] using rhoTwo_length u d 0
    | succ k ih =>
      rw [Nat.succ_mul,Nat.succ_mul]
      exact (rhoTwo_subadd _ _ _ _).trans (Nat.add_le_add_right ih _)
  refine le_trans (le_of_eq ?_) ((rhoTwo_subadd u d (L/b*b) (L%b)).trans
    (Nat.add_le_add_right (hh _) _))
  rw [Nat.div_add_mod' L b]

end
end TupleTransfer.Lower.Collision
