import TupleTransfer.ReflectedTail

/-!
# Three hits on one member

Any two primes on a member with three distinct trial divisors
have small product. In particular at most one exceeds x^(2/5).
The strict size comparison includes the endpoint x+2.
-/

open Filter Topology Real
open Finset BitstringSieve

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {x u v w y i j k n m h p q d a b t L M : ℕ}

variable {A B C I : Finset ℕ}

abbrev band (x : ℕ) := stages (fifth x) x.sqrt
abbrev startsAt (x : ℕ) := sifted {0,2} (fifth x) x
abbrev onMember (x m : ℕ) := memberHits (fifth x) x.sqrt m
abbrev hitsAt (x n : ℕ) := obstructions {0,2} (fifth x) x.sqrt n

def latePart (x : ℕ) (A : Finset ℕ) := A.filter fun i => twoFifths x < trial i
abbrev largeAt (x i j : ℕ) := largeProduct {0,2} x (fifth x) i j
abbrev farAt (x i j : ℕ) := beyond (9/10) x (trial i) (trial j)

theorem large_iff : largeAt x i j ↔ x+2 < trial i * trial j * (fifth x+1) := by
  unfold largeAt largeProduct
  rw [show width {0,2} = 2 by decide]

theorem far_left (hj : j ∈ band x) (ht : farAt x i j) : twoFifths x < trial i := by
  by_contra! h
  exact (not_le.mpr ht) ((mul_le_mul (Nat.cast_le.mpr h) (Nat.cast_le.mpr (stage_trial hj))
    (by positivity) (by positivity)).trans (product_size x))

theorem far_swap (ht : farAt x i j) : farAt x j i := by
  unfold farAt beyond
  rw [mul_comm]; exact ht

theorem late_product (hx : 0 < x) (hu : 3 ≤ fifth x)
    (hp : twoFifths x < p) (hq : p < q) : x+2 < p*q*(fifth x+1) := by
  have hr : (x:ℝ)^((2:ℝ)/5) < p := Nat.lt_of_floor_lt hp
  have hv : (x:ℝ)^((1:ℝ)/5) < (fifth x:ℝ)+1 := Nat.lt_floor_add_one _
  have hx' : (0:ℝ) < x := by positivity
  have he : (x:ℝ)^((2:ℝ)/5) * (x:ℝ)^((2:ℝ)/5) * (x:ℝ)^((1:ℝ)/5) = x := by
    rw [← Real.rpow_add hx',← Real.rpow_add hx']
    norm_num
  have h : x ≤ p*p*(fifth x+1) := by
    have hh := mul_le_mul (mul_le_mul hr.le hr.le (by positivity) (by positivity))
      hv.le (by positivity) (by positivity)
    rw [he] at hh
    exact_mod_cast hh
  have ht := Nat.mul_le_mul_right (fifth x+1) (Nat.mul_le_mul_left p hq)
  rw [Nat.mul_succ p p,add_mul] at ht
  have := Nat.mul_le_mul_right (fifth x+1) (show 1 ≤ p by omega)
  omega

theorem triple_small (hm : 0 < m) (hm' : m ≤ x+2) (ha : 3 ≤ (onMember x m).card)
    (hi : i ∈ onMember x m) (hj : j ∈ onMember x m) (hne : i ≠ j) : ¬ largeAt x i j := by
  have hh : ((onMember x m).erase i).erase j |>.Nonempty := by
    apply card_pos.mp
    rw [card_erase_of_mem (mem_erase.mpr ⟨hne.symm,hj⟩),card_erase_of_mem hi]
    omega
  obtain ⟨k,hk⟩ := hh
  obtain ⟨hkj,hki,hk⟩ := (show k ≠ j ∧ k ≠ i ∧ k ∈ onMember x m from by
    simpa only [mem_erase] using hk)
  have hc : (trial i*trial j).Coprime (trial k) :=
    Nat.coprime_mul_iff_left.mpr ⟨trial_coprime hki,trial_coprime hkj⟩
  have hd := hc.mul_dvd_of_dvd_of_dvd
    ((trial_coprime hne.symm).mul_dvd_of_dvd_of_dvd (mem_filter.mp hi).2 (mem_filter.mp hj).2)
    (mem_filter.mp hk).2
  rw [large_iff,not_lt]
  exact (Nat.mul_le_mul_left _ (above_sieve (mem_filter.mp hk).1)).trans
    ((Nat.le_of_dvd hm hd).trans hm')

theorem triple_late (hx : 0 < x) (hu : 3 ≤ fifth x)
    (hm : 0 < m) (hm' : m ≤ x+2) (ha : 3 ≤ (onMember x m).card) :
    (latePart x (onMember x m)).card ≤ 1 := by
  refine card_le_one.mpr fun i hi j hj => ?_
  obtain ⟨hi,hp⟩ := mem_filter.mp hi
  obtain ⟨hj,hq⟩ := mem_filter.mp hj
  by_contra hne
  have ht : trial i ≠ trial j :=
    fun he => hne (Nat.succ.inj (prm_strictMono.injective he))
  rcases lt_or_gt_of_ne ht with h|h
  · exact triple_small hm hm' ha hi hj hne (large_iff.mpr (late_product hx hu hp h))
  · exact triple_small hm hm' ha hj hi (Ne.symm hne) (large_iff.mpr (late_product hx hu hq h))

end
end TupleTransfer.Lower.Collision
