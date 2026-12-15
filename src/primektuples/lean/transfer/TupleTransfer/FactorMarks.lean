import BitstringSieve.Basic

/-!
# How the least prime detects the two extreme labels

For a fixed divisor p of m let r be the least prime of m. Below
the thresholds p²r and pr³ there is little room for the cofactor.
Equality at pr² belongs to neither extreme.
-/

open Filter Topology Real
open Finset BitstringSieve

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {x u v w y i j k n m h p q d a b t L M : ℕ}

variable {A B C I : Finset ℕ}

def soloWindow (y p m : ℕ) : Prop := m = p ∨ m = p*p ∨ p*y < m

instance (y p m : ℕ) : Decidable (soloWindow y p m) := by
  unfold soloWindow
  infer_instance

theorem small_cofactor (ha : 1 < a) (hd : a ∣ m) (hs : a < m.minFac^2) :
    a.Prime := by
  by_contra hn
  have hh := Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : a ≠ 1)).two_le
    ((Nat.minFac_dvd a).trans hd)
  exact (not_le.mpr hs) ((Nat.pow_le_pow_left hh 2).trans
    (Nat.minFac_sq_le_self (by omega) hn))

theorem third_prime (hp : p.Prime) (hd : p ∣ m) (hr : m.minFac.Prime)
    (hl : m < p^2*m.minFac) (hu : m < p*m.minFac^3)
    (he : p*m.minFac^2 < m) :
    ∃ q : ℕ, q.Prime ∧ q ∣ m ∧ m.minFac < q ∧ q < p := by
  have hne : p ≠ m.minFac := by
    intro h
    rw [h] at hl he
    rw [mul_comm] at hl
    omega
  obtain ⟨q,hq⟩ := ((Nat.coprime_primes hp hr).mpr hne).mul_dvd_of_dvd_of_dvd
    hd (Nat.minFac_dvd _)
  have hc : q ∣ m := by rw [hq]; exact dvd_mul_left _ _
  have ha : m.minFac < q := by
    refine Nat.lt_of_mul_lt_mul_left (a := p*m.minFac) ?_
    nlinarith only [he,hq]
  have hb : q < p := by
    refine Nat.lt_of_mul_lt_mul_left (a := p*m.minFac) ?_
    nlinarith only [hl,hq]
  have ht : q < m.minFac^2 := by
    refine Nat.lt_of_mul_lt_mul_left (a := p*m.minFac) ?_
    nlinarith only [hu,hq]
  exact ⟨q,small_cofactor (hr.one_lt.trans ha) hc ht,hc,ha,hb⟩

theorem solo_criterion (hp : p.Prime) (hd : p ∣ m) (hm : 0 < m)
    (hl : m < p^2*m.minFac) (hy : p ≤ y) :
    (∀ q : ℕ, q.Prime → q ∣ m → q ≤ y → q = p) ↔
      m < p*m.minFac^2 ∧ soloWindow y p m := by
  have hr := Nat.minFac_le_of_dvd hp.two_le hd
  have hr' := Nat.minFac_prime (show m ≠ 1 by have := Nat.le_of_dvd hm hd; have := hp.two_le; omega)
  obtain ⟨a,ha⟩ := hd
  have hh : a ∣ m := by rw [ha]; exact dvd_mul_left _ _
  have ha' : 0 < a := Nat.pos_of_ne_zero fun he => by simp [ha,he] at hm
  have hprime (hc : m < p*m.minFac^2) (ha₁ : a ≠ 1) : a.Prime := by
    apply small_cofactor (by omega : 1 < a) hh
    exact Nat.lt_of_mul_lt_mul_left (ha.symm.trans_lt hc)
  constructor
  · intro he
    have hrp := he _ hr' (Nat.minFac_dvd _) (hr.trans hy)
    have hc : m < p*m.minFac^2 := by rw [hrp] at hl ⊢; rwa [mul_comm] at hl
    refine ⟨hc,?_⟩
    by_cases h : a = 1
    · exact Or.inl (by rw [ha,h,mul_one])
    rcases le_or_gt a y with ht|ht
    · exact Or.inr (Or.inl (by rw [ha,he _ (hprime hc h) hh ht]))
    exact Or.inr (Or.inr (by rw [ha]; exact Nat.mul_lt_mul_of_pos_left ht hp.pos))
  rintro ⟨hc,hw⟩ q hq hqm hqy
  rw [ha] at hqm
  rcases hq.dvd_mul.mp hqm with h|h
  · exact ((Nat.dvd_prime hp).mp h).resolve_left hq.ne_one
  have hqa := Nat.le_of_dvd ha' h
  have hap := hprime hc (by have := hq.two_le; omega)
  have hqa' := ((Nat.dvd_prime hap).mp h).resolve_left hq.ne_one
  rw [hqa'] at hqy ⊢
  rcases hw with hw|hw|hw
  · have := Nat.eq_of_mul_eq_mul_left hp.pos (show p*a = p*1 by rw [← ha,hw,mul_one])
    exact (hap.ne_one this).elim
  · exact Nat.eq_of_mul_eq_mul_left hp.pos (ha.symm.trans hw)
  exact (not_le.mpr hw (ha.trans_le (Nat.mul_le_mul_left p hqy))).elim

end
end TupleTransfer.Lower.Collision
