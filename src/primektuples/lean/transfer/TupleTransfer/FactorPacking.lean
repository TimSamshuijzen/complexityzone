import TupleTransfer.SieveMoments
import TupleTransfer.ProductLogs

/-!
# Large conditioning products preclude eight distinct hits

The product of all distinct trial primes divides the product of the
two members, even when some primes divide both. After the specified
two primes, six more would use at least (u+1)^5 (u+2). The extra unit
on one of them takes care of the shift at a fifth-power boundary.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {H S I J : Finset ℕ} {x u v w y i j k n m h p q Q : ℕ} {a b d α β : ℝ}
variable {U : ℕ → Finset ℕ}

def largeProduct (H : Finset ℕ) (x u i j : ℕ) :=
  x + width H < trial i * trial j * (u+1)

instance (H : Finset ℕ) (x u i j : ℕ) : Decidable (largeProduct H x u i j) := by
  unfold largeProduct
  infer_instance

theorem fifth_product (x : ℕ) : x ≤ (fifth x+1)^5 := by
  have he : ((x:ℝ)^((1:ℝ)/5))^5 = x := by
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  have hh : (x:ℝ)^((1:ℝ)/5) < (fifth x:ℝ)+1 := Nat.lt_floor_add_one _
  have hv := (pow_le_pow_left₀ (by positivity) hh.le 5)
  rw [he] at hv
  exact_mod_cast hv

theorem fifth_shift (hw : width H ≤ u) (hx : x ≤ (u+1)^5) :
    x + width H ≤ (u+1)^4 * (u+2) := by
  have h : u ≤ (u+1)^4 :=
    le_trans (Nat.le_succ _) (Nat.le_self_pow (by decide : 4 ≠ 0) _)
  exact (Nat.add_le_add hx (hw.trans h)).trans_eq (by ring)

theorem six_factors (h : 6 ≤ S.card) (hu : ∀ p ∈ S, u < p) :
    (u+1)^5 * (u+2) ≤ ∏ p ∈ S, p := by
  obtain ⟨p,hp,hp'⟩ : ∃ p ∈ S, u+2 ≤ p := by
    by_contra! hne
    have hs : S ⊆ {u+1} := fun p hp => mem_singleton.mpr (by
      have := hu p hp
      have := hne p hp
      omega)
    have hh := card_le_card hs
    rw [card_singleton] at hh
    omega
  have he : 5 ≤ (S.erase p).card := by rw [card_erase_of_mem hp]; omega
  rw [← prod_erase_mul _ _ hp]
  refine Nat.mul_le_mul ?_ hp'
  refine le_trans (Nat.pow_le_pow_right (by omega : 0 < u+1) he) ?_
  rw [← prod_const]
  exact prod_le_prod' (fun q hq => hu q (mem_of_mem_erase hq))

theorem trial_product (hu : 2 ≤ u) (hk : H.card = 2) (hn : n ∈ sifted H u x)
    (y : ℕ) :
    (∏ p ∈ (obstructions H u y n).image trial, p) ≤ (x+width H)^2 := by
  obtain ⟨hl,hh⟩ := mem_filter.mp hn
  have hp : 0 < ∏ h ∈ H, (n+h) := by
    refine prod_pos fun h he => Nat.pos_of_ne_zero ?_
    intro hz
    exact coprime_primorial_iff.mp (hh h he) 2 Nat.prime_two hu (by rw [hz]; exact dvd_zero _)
  refine le_trans (Nat.le_of_dvd hp (prod_primes_dvd _ ?_ ?_)) ?_
  · intro p h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact (prm_succ_prime i).prime
  · intro p h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    obtain ⟨_,g,hg,hd⟩ := mem_filter.mp hi
    exact hd.trans (dvd_prod_of_mem _ hg)
  · rw [← hk,← prod_const]
    exact prod_le_prod' (fun h he => Nat.add_le_add (Nat.le_of_lt_succ (mem_range.mp hl)) (le_width he))

theorem seven_hits (hu : 2 ≤ u) (hk : H.card = 2) (hw : width H ≤ u)
    (hx : x ≤ (u+1)^5) (ht : largeProduct H x u i j) (hne : j ≠ i)
    (hn : n ∈ sifted H u x) (hi : i ∈ obstructions H u y n) (hj : j ∈ obstructions H u y n) :
    (obstructions H u y n).card ≤ 7 := by
  by_contra! h
  let T := (obstructions H u y n).image trial
  have hinj : Function.Injective trial := fun _ _ he => Nat.succ.inj (prm_strictMono.injective he)
  have he : T.card = (obstructions H u y n).card := card_image_of_injective _ hinj
  have ha : trial i ∈ T := mem_image_of_mem _ hi
  have hb : trial j ∈ T.erase (trial i) :=
    mem_erase.mpr ⟨hinj.ne hne,mem_image_of_mem _ hj⟩
  have hc : 6 ≤ ((T.erase (trial i)).erase (trial j)).card := by
    rw [card_erase_of_mem hb,card_erase_of_mem ha,he]
    omega
  have hs := six_factors (u := u) hc (by
    intro p hp
    obtain ⟨k,hk',rfl⟩ := mem_image.mp (mem_of_mem_erase (mem_of_mem_erase hp))
    exact (Depth.cutoff_spec u).trans_le
      (prm_strictMono.monotone (Nat.succ_le_succ (mem_Ico.mp (mem_filter.mp hk').1).1)))
  have hp : (∏ p ∈ T, p) ≤ (x+width H)^2 := trial_product hu hk hn y
  rw [← prod_erase_mul _ _ ha,← prod_erase_mul _ _ hb] at hp
  have hh : (x+width H)^2 < (u+1)^4 * (u+2) * (trial i * trial j * (u+1)) := by
    rw [sq]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (fifth_shift hw hx))
      (Nat.mul_lt_mul_of_pos_left ht (by positivity))
  apply (not_lt_of_ge hp)
  exact hh.trans_le (le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ hs)))

end
end TupleTransfer.Lower.Collision
