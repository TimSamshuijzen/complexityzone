import TupleTransfer.RhoTwo

/-!
# An extremal formulation and a finite stopping rule

A set J of positions can survive together exactly when its doubled
pattern misses at least one residue at every sieving prime.
Once 2 times the current maximum is below the next prime, the
maximum is unchanged by all further sieving.
-/

open Finset BitstringSieve

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {x u v w y i j k n m h p q d a b t L M : ℕ}

variable {J H : Finset ℕ}

def doubled (d : ℕ) (J : Finset ℕ) :=
  J.image (fun j => d*j) ∪ J.image (fun j => d*j+2)

theorem doubled_card (d : ℕ) (J : Finset ℕ) : (doubled d J).card ≤ 2*J.card := by
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)

theorem doubled_iff :
    Candidate (primorial u) (doubled d J) a ↔
      ∀ j ∈ J, Candidate (primorial u) {0,2} (a+d*j) := by
  constructor
  · intro hs j hj h hh
    simp only [mem_insert,mem_singleton] at hh
    rcases hh with rfl|rfl
    · rw [add_zero]
      exact hs _ (mem_union_left _ (mem_image_of_mem _ hj))
    · rw [add_assoc]
      exact hs _ (mem_union_right _ (mem_image_of_mem _ hj))
  · intro hs h hh
    rcases mem_union.mp hh with he|he <;> obtain ⟨j,hj,rfl⟩ := mem_image.mp he
    · simpa only [add_zero] using hs j hj 0 (by simp)
    · rw [← add_assoc]; exact hs j hj 2 (by simp)

theorem period_positive :
    0 < candidateCount (primorial u) H ↔ ∀ r : ℕ, r.Prime → r ≤ u → nu H r < r := by
  rw [candidateCount_primorial]
  constructor
  · intro h r hr hu
    by_contra! he
    have hz : r - nu H r = 0 := Nat.sub_eq_zero_of_le he
    rw [prod_eq_zero (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hu),hr⟩) hz] at h
    omega
  · intro h
    apply prod_pos
    intro r hr
    obtain ⟨hl,hp⟩ := mem_filter.mp hr
    exact Nat.sub_pos_of_lt (h r hp (Nat.le_of_lt_succ (mem_range.mp hl)))

theorem rhoTwo_iff :
    k ≤ rhoTwo u d L ↔ ∃ J ⊆ range L, k ≤ J.card ∧
      ∀ r : ℕ, r.Prime → r ≤ u → nu (doubled d J) r < r := by
  constructor
  · intro hk
    obtain ⟨a,ha,he⟩ := exists_mem_eq_sup (range (primorial u))
      (nonempty_range_iff.mpr (primorial_pos _).ne') (fun a => (twinWindow u d L a).card)
    rw [rhoTwo,he] at hk
    refine ⟨_,filter_subset _ _,hk,period_positive.mp (card_pos.mpr ⟨a,?_⟩)⟩
    exact mem_filter.mpr ⟨ha,doubled_iff.mpr (fun _ hj => (mem_filter.mp hj).2)⟩
  · rintro ⟨J,hl,hk,hs⟩
    obtain ⟨a,ha⟩ := card_pos.mp (period_positive.mpr hs)
    have he := doubled_iff.mp (mem_filter.mp ha).2
    exact hk.trans ((card_le_card (show J ⊆ twinWindow u d L a from fun j hj =>
      mem_filter.mpr ⟨hl hj,he j hj⟩)).trans (window_le _ _ _ _))

theorem rhoTwo_stable (hv : v ≤ u)
    (hh : ∀ r : ℕ, r.Prime → v < r → 2 * rhoTwo v d L < r) :
    rhoTwo u d L = rhoTwo v d L := by
  refine le_antisymm (rhoTwo_mono hv le_rfl) (rhoTwo_iff.mpr ?_)
  obtain ⟨J,hl,hk,hs⟩ := rhoTwo_iff.mp (le_refl (rhoTwo v d L))
  have he : J.card ≤ rhoTwo v d L := rhoTwo_iff.mpr ⟨J,hl,le_rfl,hs⟩
  refine ⟨J,hl,hk,fun r hr _ => ?_⟩
  rcases le_or_gt r v with h|h
  · exact hs r hr h
  · exact lt_of_le_of_lt ((nu_le_card _ _).trans
      ((doubled_card d J).trans (Nat.mul_le_mul_left _ he))) (hh r hr h)

end
end TupleTransfer.Lower.Collision
