import TupleTransfer.MixedWindow

/-!
# Separate product tests on the two members

With p already dividing m, k additional trial primes require
at least p*(u+1)^k, with strict inequality for k ≥ 2 since the
primes are distinct. Apply this to both members in either orientation.
-/

open Finset BitstringSieve

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {x u v w y i j k n m h p q d a b t L M : ℕ}

def memberHits (u y m : ℕ) := (stages u y).filter fun i => trial i ∣ m

def extraCost (u k : ℕ) := (u+1)^k + if 2 ≤ k then 1 else 0

theorem extra_le {S : Finset ℕ} (hk : k ≤ S.card) (hu : ∀ p ∈ S, u < p) :
    extraCost u k ≤ ∏ p ∈ S, p := by
  have hh : (u+1)^k ≤ (u+1)^S.card := Nat.pow_le_pow_right (by omega) hk
  unfold extraCost
  split
  next h =>
    obtain ⟨p,hp,hg⟩ : ∃ p ∈ S, u+1 < p := by
      by_contra! hne
      have hs : S ⊆ {u+1} := fun p hp => mem_singleton.mpr (le_antisymm (hne p hp) (hu p hp))
      have hc := card_le_card hs
      rw [card_singleton] at hc; omega
    have hs : (u+1)^(S.erase p).card ≤ ∏ r ∈ S.erase p, r := by
      rw [← prod_const]
      exact prod_le_prod' fun r hr => hu r (mem_of_mem_erase hr)
    refine Nat.succ_le_of_lt (hh.trans_lt ?_)
    rw [← prod_erase_mul _ _ hp,← card_erase_add_one hp,pow_succ]
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hg (by positivity)) (Nat.mul_le_mul_right _ hs)
  next =>
    rw [add_zero]
    refine hh.trans ?_
    rw [← prod_const]
    exact prod_le_prod' fun p hp => hu p hp

theorem member_limit (hi : i ∈ stages u y) (hm : 0 < m) (hp : trial i ∣ m)
    (ht : m < trial i * extraCost u k) : (memberHits u y m).card ≤ k := by
  let T := (memberHits u y m).image trial
  have hh : trial i ∈ T := mem_image_of_mem _ (mem_filter.mpr ⟨hi,hp⟩)
  have he : T.card = (memberHits u y m).card := card_image_of_injective _ fun _ _ h =>
    Nat.succ.inj (prm_strictMono.injective h)
  by_contra! h
  have hk : k ≤ (T.erase (trial i)).card := by rw [card_erase_of_mem hh,he]; omega
  have hs : extraCost u k ≤ ∏ p ∈ T.erase (trial i), p := by
    apply extra_le hk
    intro p he
    obtain ⟨j,hj,rfl⟩ := mem_image.mp (mem_of_mem_erase he)
    exact above_sieve (mem_filter.mp hj).1
  have hd : (∏ p ∈ T, p) ∣ m := by
    apply prod_primes_dvd
    · intro p h
      obtain ⟨j,_,rfl⟩ := mem_image.mp h
      exact (prm_succ_prime j).prime
    · intro p h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hj).2
  rw [← mul_prod_erase _ _ hh] at hd
  exact (not_le.mpr ht) ((Nat.mul_le_mul_left _ hs).trans (Nat.le_of_dvd hm hd))

theorem opposite_limit (hu : 3 ≤ u) (hi : i ∈ stages u y) (hj : j ∈ stages u y)
    (hn : n ∈ mixedStarts x u (trial i) (trial j))
    (hp : x+2 < trial i * extraCost u k) (hq : x+2 < trial j * extraCost u t) :
    (obstructions {0,2} u y n).card ≤ k+t := by
  obtain ⟨hs,ho⟩ := mem_filter.mp hn
  obtain ⟨hl,ha⟩ := mem_filter.mp hs
  have h := mem_range.mp hl
  have hn' : 0 < n := Nat.pos_of_ne_zero (fun he =>
    coprime_primorial_iff.mp (ha 0 (by simp)) 2 Nat.prime_two (by omega) (by simp [he]))
  have he : obstructions {0,2} u y n = memberHits u y n ∪ memberHits u y (n+2) := by
    ext r
    simp [obstructions,memberHits,and_or_left]
  rw [he]
  refine (card_union_le _ _).trans ?_
  rcases ho with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact Nat.add_le_add (member_limit hi hn' h₁ (lt_of_le_of_lt (by omega) hp))
      (member_limit hj (by omega) h₂ (lt_of_le_of_lt (by omega) hq))
  · rw [add_comm k t]
    exact Nat.add_le_add (member_limit hj hn' h₂ (lt_of_le_of_lt (by omega) hq))
      (member_limit hi (by omega) h₁ (lt_of_le_of_lt (by omega) hp))

theorem mixed_subset (hv : v ≤ x) :
    mixedStarts v u p q ⊆ mixedStarts x u p q := by
  intro n hn
  obtain ⟨hs,ho⟩ := mem_filter.mp hn
  obtain ⟨hl,ha⟩ := mem_filter.mp hs
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨range_mono (Nat.succ_le_succ hv) hl,ha⟩,ho⟩

end
end TupleTransfer.Lower.Collision
