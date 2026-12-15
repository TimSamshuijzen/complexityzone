import TupleTransfer.TripleStar

/-!
# Counting the ordered mixed tail pairs through one start

The obstruction set splits into disjoint sets on the two members.
Once a mixed tail pair occurs, each set has size at most three,
and a three-element set contains at most one possible tail prime.
-/

open Filter Topology Real
open Finset BitstringSieve

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {x u v w y i j k n m h p q d a b t L M : ℕ}

variable {A B C I : Finset ℕ}

def farMixed (x n : ℕ) (e : ℕ × ℕ) :=
  farAt x e.1 e.2 ∧ oppositeHits (trial e.1) (trial e.2) n

instance (x n : ℕ) : DecidablePred (farMixed x n) :=
  fun _ => by unfold farMixed; infer_instance

def mixedEdges (x n : ℕ) := (hitsAt x n).offDiag.filter (farMixed x n)

theorem member_union (x n : ℕ) :
    hitsAt x n = onMember x n ∪ onMember x (n+2) := by
  ext i
  simp [hitsAt,obstructions,onMember,memberHits,and_or_left]

theorem member_disjoint (hu : 3 ≤ fifth x) (n : ℕ) :
    Disjoint (onMember x n) (onMember x (n+2)) := by
  refine disjoint_left.mpr fun i hi hj => ?_
  have := above_sieve (mem_filter.mp hi).1
  exact one_member (by omega : 2 < trial i) (mem_filter.mp hi).2 (mem_filter.mp hj).2

theorem member_sum (hu : 3 ≤ fifth x) (n : ℕ) :
    (hitsAt x n).card = (onMember x n).card + (onMember x (n+2)).card := by
  rw [member_union,card_union_of_disjoint (member_disjoint hu n)]

theorem start_range (hu : 3 ≤ fifth x) (hn : n ∈ startsAt x) :
    0 < n ∧ n ≤ x := by
  obtain ⟨hl,ha⟩ := mem_filter.mp hn
  exact ⟨Nat.pos_of_ne_zero fun he => coprime_primorial_iff.mp
    (ha 0 (by simp)) 2 Nat.prime_two (by omega) (by simp [he]),
    Nat.le_of_lt_succ (mem_range.mp hl)⟩

theorem mixed_split (hx : 0 < x) (hu : 3 ≤ fifth x) (hn : n ∈ startsAt x)
    (he : (mixedEdges x n).Nonempty) :
    (onMember x n).card ≤ 3 ∧ (onMember x (n+2)).card ≤ 3 := by
  obtain ⟨⟨i,j⟩,he⟩ := he
  obtain ⟨hs,ht,ho⟩ := mem_filter.mp he
  obtain ⟨hi,hj,_⟩ := mem_offDiag.mp hs
  have ha : i ∈ band x := (mem_filter.mp hi).1
  have hb : j ∈ band x := (mem_filter.mp hj).1
  have hp := tail_member hx hu ha hb ht
  have hq := tail_member hx hu hb ha (far_swap ht)
  obtain ⟨hpos,hle⟩ := start_range hu hn
  change oppositeHits (trial i) (trial j) n at ho
  rcases ho with ⟨h,h'⟩|⟨h,h'⟩
  · exact ⟨member_limit ha hpos h (lt_of_le_of_lt (by omega) hp),
      member_limit hb (by omega) h' (lt_of_le_of_lt (by omega) hq)⟩
  · exact ⟨member_limit hb hpos h' (lt_of_le_of_lt (by omega) hq),
      member_limit ha (by omega) h (lt_of_le_of_lt (by omega) hp)⟩

theorem edges_le (x n : ℕ) :
    (mixedEdges x n).card ≤
      2 * (latePart x (onMember x n)).card * (latePart x (onMember x (n+2))).card := by
  let A := latePart x (onMember x n)
  let B := latePart x (onMember x (n+2))
  have hs : mixedEdges x n ⊆ (A ×ˢ B) ∪ (B ×ˢ A) := by
    rintro ⟨i,j⟩ he
    obtain ⟨hs,ht,ho⟩ := mem_filter.mp he
    obtain ⟨hi,hj,_⟩ := mem_offDiag.mp hs
    have ha : i ∈ band x := (mem_filter.mp hi).1
    have hb : j ∈ band x := (mem_filter.mp hj).1
    have hp := far_left hb ht
    have hq := far_left ha (far_swap ht)
    change oppositeHits (trial i) (trial j) n at ho
    rcases ho with ⟨h,h'⟩|⟨h,h'⟩
    · exact mem_union_left _ (mem_product.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨ha,h⟩,hp⟩,
        mem_filter.mpr ⟨mem_filter.mpr ⟨hb,h'⟩,hq⟩⟩)
    · exact mem_union_right _ (mem_product.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨ha,h⟩,hp⟩,
        mem_filter.mpr ⟨mem_filter.mpr ⟨hb,h'⟩,hq⟩⟩)
  refine ((card_le_card hs).trans (card_union_le _ _)).trans ?_
  rw [card_product,card_product]
  change A.card * B.card + B.card * A.card ≤ 2 * A.card * B.card
  exact le_of_eq (by ring)

end
end TupleTransfer.Lower.Collision
