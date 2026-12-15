import TupleTransfer.TailTriples

/-!
# Large pairs on two triples have a common endpoint

Within either member the product of two hits times (u+1) is
at most x+2. Multiplying two disjoint cross-pair inequalities
would contradict these two bounds. A bipartite graph with
pairwise intersecting edges is a star.
-/

open Filter Topology Real
open Finset BitstringSieve

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {x u v w y i j k n m h p q d a b t L M : ℕ}

variable {A B C I : Finset ℕ}

def crossLarge (x : ℕ) (A B : Finset ℕ) :=
  (A ×ˢ B).filter fun e => largeAt x e.1 e.2

theorem cross_meet (ha : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → ¬ largeAt x i j)
    (hb : ∀ i ∈ B, ∀ j ∈ B, i ≠ j → ¬ largeAt x i j)
    {e f : ℕ × ℕ} (he : e ∈ crossLarge x A B) (hf : f ∈ crossLarge x A B) :
    e.1 = f.1 ∨ e.2 = f.2 := by
  obtain ⟨he,hp⟩ := mem_filter.mp he
  obtain ⟨hf,hq⟩ := mem_filter.mp hf
  obtain ⟨hi,hj⟩ := mem_product.mp he
  obtain ⟨hk,hl⟩ := mem_product.mp hf
  by_contra! h
  have h₁ := not_lt.mp (mt large_iff.mpr (ha _ hi _ hk h.1))
  have h₂ := not_lt.mp (mt large_iff.mpr (hb _ hj _ hl h.2))
  have h₃ := Nat.mul_lt_mul_of_lt_of_lt (large_iff.mp hp) (large_iff.mp hq)
  exact (not_le.mpr h₃) (le_trans (le_of_eq (by ring)) (Nat.mul_le_mul h₁ h₂))

theorem cross_star (ha : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → ¬ largeAt x i j)
    (hb : ∀ i ∈ B, ∀ j ∈ B, i ≠ j → ¬ largeAt x i j)
    (hA : A.card ≤ 3) (hB : B.card ≤ 3) : (crossLarge x A B).card ≤ 3 := by
  by_cases h : Set.InjOn Prod.fst (↑(crossLarge x A B) : Set (ℕ × ℕ))
  · exact (card_le_card_of_injOn Prod.fst
      (fun _ he => (mem_product.mp (mem_filter.mp he).1).1) h).trans hA
  have ex : ∃ e ∈ crossLarge x A B, ∃ f ∈ crossLarge x A B, e.1 = f.1 ∧ e.2 ≠ f.2 := by
    by_contra! he
    exact h (fun e he' f hf' h₁ => Prod.ext h₁ (he e he' f hf' h₁))
  obtain ⟨e,he,f,hf,h₁,h₂⟩ := ex
  have hh (g : ℕ × ℕ) (hg : g ∈ crossLarge x A B) : g.1 = e.1 := by
    rcases cross_meet ha hb hg he with h|h
    · exact h
    rcases cross_meet ha hb hg hf with h'|h'
    · exact h'.trans h₁.symm
    exact (h₂ (h.symm.trans h')).elim
  refine le_trans (card_le_card_of_injOn Prod.snd
    (fun _ hg => (mem_product.mp (mem_filter.mp hg).1).2) ?_) hB
  exact fun g hg k hk heq => Prod.ext ((hh g hg).trans (hh k hk).symm) heq

def fixedEdges (x : ℕ) (A : Finset ℕ) :=
  A.offDiag.filter fun e => ¬ largeAt x e.1 e.2

theorem six_fixed (ha : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → ¬ largeAt x i j)
    (hb : ∀ i ∈ B, ∀ j ∈ B, i ≠ j → ¬ largeAt x i j)
    (hA : A.card = 3) (hB : B.card = 3) (hc : (A ∪ B).card = 6) :
    24 ≤ (fixedEdges x (A ∪ B)).card := by
  let L := (A ∪ B).offDiag.filter fun e => largeAt x e.1 e.2
  have hs : L ⊆ crossLarge x A B ∪ crossLarge x B A := by
    intro e he
    obtain ⟨he,hl⟩ := mem_filter.mp he
    obtain ⟨hi,hj,hne⟩ := mem_offDiag.mp he
    rcases mem_union.mp hi with hi|hi <;> rcases mem_union.mp hj with hj|hj
    · exact (ha _ hi _ hj hne hl).elim
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩,hl⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩,hl⟩)
    · exact (hb _ hi _ hj hne hl).elim
  have he : L.card ≤ 6 := (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add (cross_star ha hb hA.le hB.le) (cross_star hb ha hB.le hA.le)))
  have ht : L.card + (fixedEdges x (A ∪ B)).card = 30 := by
    unfold L fixedEdges
    rw [filter_card_add_filter_neg_card_eq_card,offDiag_card,hc]
  omega

theorem three_fixed (ha : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → ¬ largeAt x i j)
    (hA : A.card = 3) (hs : A ⊆ C) : 6 ≤ (fixedEdges x C).card := by
  have hh : A.offDiag ⊆ fixedEdges x C := by
    intro e he
    obtain ⟨hi,hj,hne⟩ := mem_offDiag.mp he
    exact mem_filter.mpr ⟨offDiag_mono hs he,ha _ hi _ hj hne⟩
  have h := card_le_card hh
  rwa [offDiag_card,hA] at h

end
end TupleTransfer.Lower.Collision
