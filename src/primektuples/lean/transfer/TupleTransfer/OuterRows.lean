import TupleTransfer.SignedTail

/-!
# Removal of same-member products through the square root

At a fixed first trial p and offset h, a forced product satisfies
n+h=pq, so q is unique. In the last rows we therefore pay only
for starts in one residue modulo p. This uses the initial sieve,
independently of which prime was the first obstruction of a start.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {H S I J : Finset ℕ} {x u v w y i j k n m h p q Q : ℕ} {a b d α β : ℝ}
variable {U : ℕ → Finset ℕ}

def sameCount (H : Finset ℕ) (x u y i j : ℕ) :=
  (((cell H x u y i j).filter (omitTogether H x u i j)).card:ℝ)

def sameRow (H : Finset ℕ) (x u y i : ℕ) :=
  ∑ j ∈ (stages u y).erase i, sameCount H x u y i j

def sameMass (H : Finset ℕ) (x u y : ℕ) :=
  ∑ i ∈ stages u y, sameRow H x u y i

theorem same_row_count (hu : 2 ≤ u) (H : Finset ℕ) (x y i : ℕ) :
    sameRow H x u y i ≤ (y:ℝ)*H.card := by
  have hh (j : ℕ) (hj : j ∈ (stages u y).erase i) :
      sameCount H x u y i j ≤ (H.card:ℝ) :=
    Nat.cast_le.mpr (omitted_card hu (mem_erase.mp hj).1 (filter_subset _ _))
  have hs := sum_le_sum hh
  rw [sum_const,nsmul_eq_mul] at hs
  exact hs.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    ((card_le_card (erase_subset _ _)).trans (stages_card u y))) (by positivity))

def productStarts (H : Finset ℕ) (x u i j h : ℕ) :=
  (sifted H u x).filter fun n => n+h = trial i * trial j

theorem same_row_sum (hu : 2 ≤ u) (H : Finset ℕ) (x y i : ℕ) :
    sameRow H x u y i ≤
      ∑ h ∈ H, ∑ j ∈ (stages u y).erase i, ((productStarts H x u i j h).card:ℝ) := by
  rw [sum_comm]
  refine sum_le_sum fun j hj => ?_
  have hs : (cell H x u y i j).filter (omitTogether H x u i j) ⊆
      H.biUnion (productStarts H x u i j) := by
    intro n hn
    obtain ⟨hc,ht,h,hh,hi,hj'⟩ := mem_filter.mp hn
    have hl := (mem_filter.mp hc).1
    exact mem_biUnion.mpr ⟨h,hh,mem_filter.mpr
      ⟨hl,forced_product hu hl (mem_erase.mp hj).1 hh hi hj' ht⟩⟩
  unfold sameCount
  rw [← Nat.cast_sum]
  exact Nat.cast_le.mpr ((card_le_card hs).trans card_biUnion_le)

theorem product_starts_class (H : Finset ℕ) (x u y i h : ℕ) :
    (∑ j ∈ (stages u y).erase i, ((productStarts H x u i j h).card:ℝ)) ≤
      classCount H (Depth.cutoff u) (trial i) (-(h:ZMod (trial i))) (x+1) := by
  let T (j : ℕ) := productStarts H x u i j h
  have hd : (↑((stages u y).erase i) : Set ℕ).PairwiseDisjoint T := by
    intro j _ k _ hne
    refine disjoint_left.mpr fun n hj hk => hne ?_
    have he := (mem_filter.mp hj).2.symm.trans (mem_filter.mp hk).2
    exact Nat.succ.inj (prm_strictMono.injective (Nat.eq_of_mul_eq_mul_left
      (prm_succ_prime i).pos he))
  rw [← Nat.cast_sum,← card_biUnion hd,classCount,cutoff_primorial]
  apply Nat.cast_le.mpr
  refine card_le_card fun n hn => ?_
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp hn
  obtain ⟨hs,he⟩ := mem_filter.mp hj
  obtain ⟨hl,hc⟩ := mem_filter.mp hs
  refine mem_filter.mpr ⟨hl,eq_neg_of_add_eq_zero_left ?_,hc⟩
  rw [← Nat.cast_add,ZMod.natCast_zmod_eq_zero_iff_dvd,he]
  exact dvd_mul_right _ _

theorem same_row_bound {K : ℝ} (s : Segment H x u y K) (hu : 2 ≤ u) (hi : i ∈ stages u y) :
    sameRow H x u y i ≤ Depth.upperFactor H * expectedStarts H x u * freq H i := by
  have hp := (s.primes hi).2
  have he : (prm (Depth.cutoff u):ℝ) ≤ (↑(x+1:ℕ):ℝ) / trial i := by
    rw [le_div_iff₀ (Nat.cast_pos.mpr (prm_succ_prime i).pos)]
    have hl := prm_strictMono.monotone (show Depth.cutoff u ≤ i+1 from
      (mem_Ico.mp hi).1.trans (Nat.le_succ _))
    exact_mod_cast (Nat.mul_le_mul_right _ hl).trans ((Nat.le_sqrt.mp hp).trans (Nat.le_succ x))
  have hg := stage_coprime hi
  rw [← cutoff_primorial u] at hg
  have ht (h : ℕ) (_ : h ∈ H) := (product_starts_class H x u y i h).trans
    (Depth.class_upper s.adm (prm_succ_prime i).pos _ hg _ _ he)
  refine (same_row_sum hu H x y i).trans ((sum_le_sum ht).trans_eq ?_)
  rw [sum_const,nsmul_eq_mul,s.frequency hi,expectedStarts,Nat.cast_add,Nat.cast_one]
  rw [show rho H (prm (Depth.cutoff u)) = rho H u from dens_cut H u]
  unfold Depth.upperFactor
  ring

end
end TupleTransfer.Lower.Collision
