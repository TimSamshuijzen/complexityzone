import TupleTransfer.HitPatterns

/-!
# Exact factorization at six hits

In a mixed tail occurrence with six hits each member is the
squarefree product of its three trial divisors. No prime power
or further cofactor can be hidden from the count.
-/

open Filter Topology Real
open Finset BitstringSieve

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {x u v w y i j k n m h p q d a b t L M : ℕ}

variable {A B C I : Finset ℕ}

def memberFactors (x m : ℕ) := (onMember x m).image trial

theorem three_exact (hm : 0 < m) (hs : m.Coprime (primorial (fifth x)))
    (ha : (onMember x m).card = 3) (hi : i ∈ onMember x m)
    (ht : m < trial i * extraCost (fifth x) 3) :
    m = ∏ p ∈ memberFactors x m, p := by
  let T := memberFactors x m
  have hh : trial i ∈ T := mem_image_of_mem _ hi
  have he : T.card = (onMember x m).card := card_image_of_injective _ fun _ _ h =>
    Nat.succ.inj (prm_strictMono.injective h)
  have hk : 2 ≤ (T.erase (trial i)).card := by rw [card_erase_of_mem hh,he,ha]
  have hb : extraCost (fifth x) 2 ≤ ∏ p ∈ T.erase (trial i), p := by
    refine extra_le hk ?_
    intro p hp
    obtain ⟨j,hj,rfl⟩ := mem_image.mp (mem_of_mem_erase hp)
    exact above_sieve (mem_filter.mp hj).1
  have hd : (∏ p ∈ T, p) ∣ m := by
    apply prod_primes_dvd
    · intro p h
      obtain ⟨j,_,rfl⟩ := mem_image.mp h
      exact (prm_succ_prime j).prime
    · intro p h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hj).2
  obtain ⟨k,hk⟩ := hd
  have hone : k = 1 := by
    by_contra hne
    have hz : k ≠ 0 := by intro h; rw [hk,h,mul_zero] at hm; omega
    have hl : fifth x < k := by
      by_contra! h
      exact coprime_primorial_iff.mp hs _ (Nat.minFac_prime hne)
        ((Nat.minFac_le (Nat.pos_of_ne_zero hz)).trans h) (by rw [hk]; exact dvd_mul_of_dvd_right (Nat.minFac_dvd _) _)
    have hc : extraCost (fifth x) 3 ≤ extraCost (fifth x) 2 * (fifth x+1) := by
      norm_num [extraCost,pow_succ]
      nlinarith
    apply (not_le.mpr ht)
    rw [hk,← mul_prod_erase _ _ hh,mul_assoc]
    exact Nat.mul_le_mul_left _ (hc.trans (Nat.mul_le_mul hb hl))
  rwa [hone,mul_one] at hk

theorem six_products (hx : 0 < x) (hu : 3 ≤ fifth x) (hn : n ∈ startsAt x)
    (he : (mixedEdges x n).Nonempty) (ht : (hitsAt x n).card = 6) :
    n = (∏ p ∈ memberFactors x n, p) ∧ n+2 = ∏ p ∈ memberFactors x (n+2), p := by
  obtain ⟨hl,hr,_⟩ := six_pattern hx hu hn he ht
  obtain ⟨⟨i,j⟩,he⟩ := he
  obtain ⟨hs,hf,ho⟩ := mem_filter.mp he
  obtain ⟨hi,hj,_⟩ := mem_offDiag.mp hs
  have ha : i ∈ band x := (mem_filter.mp hi).1
  have hb : j ∈ band x := (mem_filter.mp hj).1
  have hp := tail_member hx hu ha hb hf
  have hq := tail_member hx hu hb ha (far_swap hf)
  obtain ⟨hpos,hle⟩ := start_range hu hn
  have hc := (mem_filter.mp hn).2
  have h₁ := hc 0 (by simp)
  rw [add_zero] at h₁
  have h₂ := hc 2 (by simp)
  change oppositeHits (trial i) (trial j) n at ho
  rcases ho with ⟨h,h'⟩|⟨h,h'⟩
  · exact ⟨three_exact hpos h₁ hl (mem_filter.mpr ⟨ha,h⟩) (lt_of_le_of_lt (by omega) hp),
      three_exact (by omega) h₂ hr (mem_filter.mpr ⟨hb,h'⟩) (lt_of_le_of_lt (by omega) hq)⟩
  · exact ⟨three_exact hpos h₁ hl (mem_filter.mpr ⟨hb,h'⟩) (lt_of_le_of_lt (by omega) hq),
      three_exact (by omega) h₂ hr (mem_filter.mpr ⟨ha,h⟩) (lt_of_le_of_lt (by omega) hp)⟩

end
end TupleTransfer.Lower.Collision
