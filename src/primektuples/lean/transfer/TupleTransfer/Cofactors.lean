import TupleTransfer.GainLines

/-!
# Cofactors after conditioning on two primes

Keep the specified primes wherever they occur. Take one least factor
of the remaining cofactor and test the quotient for primality. For a
sifted member the unanswered part must have at least two factors
above u, while every additional distinct trial consumes a factor
of size at least u+1.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {H S I J : Finset ℕ} {x u v w y i j k n m h p q Q : ℕ} {a b d α β : ℝ}
variable {U : ℕ → Finset ℕ}

def takePrime (p m : ℕ) := if p ∣ m then p else 1

def picked (p q m : ℕ) := takePrime p m * takePrime q m

theorem picked_dvd (hc : p.Coprime q) (m : ℕ) : picked p q m ∣ m := by
  unfold picked takePrime
  split_ifs with hp hq hq
  · exact hc.mul_dvd_of_dvd_of_dvd hp hq
  · rwa [mul_one]
  · rwa [one_mul]
  · simp

def remainderAt (p q m : ℕ) := m / picked p q m

def tailAt (p q m : ℕ) :=
  let r := remainderAt p q m
  r / r.minFac

def knownPart (p q m : ℕ) :=
  if (tailAt p q m).Prime then m else picked p q m * (remainderAt p q m).minFac

def unseenPart (p q m : ℕ) :=
  if (tailAt p q m).Prime then 1 else tailAt p q m

theorem member_product (hc : p.Coprime q) (m : ℕ) :
    knownPart p q m * unseenPart p q m = m := by
  unfold knownPart unseenPart
  split
  · exact mul_one _
  · rw [mul_assoc,tailAt,Nat.mul_div_cancel' (Nat.minFac_dvd _),remainderAt,
      Nat.mul_div_cancel' (picked_dvd hc m)]

theorem picked_known (hc : p.Coprime q) (m : ℕ) : picked p q m ∣ knownPart p q m := by
  unfold knownPart
  split
  · exact picked_dvd hc m
  · exact dvd_mul_right _ _

theorem rough_member (hu : 2 ≤ u) (hn : n ∈ sifted H u x) (hh : h ∈ H) : 0 < n+h := by
  by_contra!
  exact coprime_primorial_iff.mp ((mem_filter.mp hn).2 h hh) 2 Nat.prime_two hu
    (by rw [show n+h = 0 by omega]; exact dvd_zero _)

theorem rough_factor (hn : n ∈ sifted H u x) (hh : h ∈ H) (hd : m ∣ n+h) (hm : m ≠ 1) :
    u+1 ≤ m.minFac := by
  exact Nat.lt_of_not_ge (fun hl => coprime_primorial_iff.mp ((mem_filter.mp hn).2 h hh)
    _ (Nat.minFac_prime hm) hl ((Nat.minFac_dvd m).trans hd))

/-- The factor check is conclusive below the cubic cofactor threshold. -/
theorem unseen_one (hc : p.Coprime q) (hu : 2 ≤ u) (hn : n ∈ sifted H u x) (hh : h ∈ H)
    (ht : n+h < picked p q (n+h) * (u+1)^3) : unseenPart p q (n+h) = 1 := by
  unfold unseenPart
  split
  · rfl
  next hnp =>
    by_contra hne
    let r := remainderAt p q (n+h)
    let t := tailAt p q (n+h)
    have he : picked p q (n+h) * r = n+h := Nat.mul_div_cancel' (picked_dvd hc _)
    have he' : r.minFac * t = r := Nat.mul_div_cancel' (Nat.minFac_dvd _)
    have hd : r ∣ n+h := Dvd.intro_left _ he
    have hd' : t ∣ r := Dvd.intro_left _ he'
    have hpos := Nat.pos_of_dvd_of_pos (hd'.trans hd) (rough_member hu hn hh)
    have hr : r ≠ 1 := fun h => hne (Nat.eq_one_of_dvd_one (h ▸ hd' : t ∣ 1))
    have ht' := rough_factor hn hh (hd'.trans hd) hne
    have hl : (u+1)^2 ≤ t := (Nat.pow_le_pow_left ht' _).trans
      (Nat.minFac_sq_le_self hpos hnp)
    have hl' : (u+1)^3 ≤ r := by
      rw [pow_succ']
      exact (Nat.mul_le_mul (rough_factor hn hh hd hr) hl).trans_eq he'
    exact (not_le.mpr ht) ((Nat.mul_le_mul_left _ hl').trans_eq he)

def partTrials (u y m : ℕ) := (stages u y).filter (fun k => trial k ∣ m)

theorem part_limit (hu : 2 ≤ u) (hn : n ∈ sifted H u x) (hh : h ∈ H) (hd : m ∣ n+h) :
    (partTrials u y m).card ≤ Nat.log (u+1) m := by
  let T := (partTrials u y m).image trial
  have hp (p : ℕ) (h : p ∈ T) : p.Prime ∧ p ∣ m := by
    obtain ⟨k,hk,rfl⟩ := mem_image.mp h
    exact ⟨prm_succ_prime k,(mem_filter.mp hk).2⟩
  have hl (p : ℕ) (h : p ∈ T) : u+1 ≤ p := by
    obtain ⟨hp',hm⟩ := hp p h
    exact Nat.lt_of_not_ge (fun hle => coprime_primorial_iff.mp ((mem_filter.mp hn).2 _ hh)
      _ hp' hle (hm.trans hd))
  have he : T.card = (partTrials u y m).card :=
    card_image_of_injective _ (fun _ _ h => Nat.succ.inj (prm_strictMono.injective h))
  rw [← he]
  apply Nat.le_log_of_pow_le (by omega)
  rw [← prod_const]
  exact (prod_le_prod' hl).trans (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hd (rough_member hu hn hh))
    (prod_primes_dvd m (fun p h => (hp p h).1.prime) (fun p h => (hp p h).2)))

end
end TupleTransfer.Lower.Collision
