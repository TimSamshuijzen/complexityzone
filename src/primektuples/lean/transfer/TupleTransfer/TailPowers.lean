import BitstringSieve.Basic

/-!
# Strict product cutoffs including the shifted endpoint

Write v = floor(x^(1/5))+1. For a prime p above x^(2/5), the two
products p²v and pv³ both exceed x+2. The prime cannot equal v².
-/

open Filter Topology Real
open Finset BitstringSieve

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {x u v w y i j k n m h p q d a b t L M : ℕ}

variable {A B C I : Finset ℕ}

theorem fifth_power_lt (hp : (x:ℝ)^((2:ℝ)/5) < p) : x^2 < p^5 := by
  have hh := pow_lt_pow_left₀ hp (by positivity) (by decide : (5:ℕ) ≠ 0)
  rw [← Real.rpow_mul_natCast (by positivity)] at hh
  norm_num at hh
  exact_mod_cast hh

theorem shifted_products (hv : 4 ≤ v) (hp : p.Prime) (hl : v ≤ p)
    (hx : x ≤ v^5) (hs : x^2 < p^5) : x+2 < p^2*v ∧ x+2 < p*v^3 := by
  have hne : p ≠ v^2 := by
    intro he
    have hd : v ∣ p := by rw [he,sq]; exact dvd_mul_right _ _
    rcases (Nat.dvd_prime hp).mp hd with h|h
    · omega
    · nlinarith
  rcases lt_or_gt_of_ne hne with h|h
  · have hh : p^5 + p^4 ≤ (p^2*v)^2 := by
      convert Nat.mul_le_mul_left (p^4) (show p+1 ≤ v^2 from h) using 1
      ring
    have hh' : x < p^2*v := by
      by_contra! hle
      have := Nat.pow_le_pow_left hle 2
      omega
    have hf : 4*(x+1) ≤ p^4 := by
      calc
        _ ≤ 4*(p^2*v) := Nat.mul_le_mul_left 4 hh'
        _ = p^2*(4*v) := by ring
        _ ≤ p^2*p^2 := Nat.mul_le_mul_left _ (by nlinarith)
        _ = p^4 := by ring
    have ht : x+2 < p^2*v := by
      by_contra! hle
      have := Nat.pow_le_pow_left hle 2
      nlinarith only [this,hf,hs,hh]
    exact ⟨ht, ht.trans_le (by
      convert Nat.mul_le_mul_left (p*v) h.le using 1 <;> ring)⟩
  · have hh := Nat.mul_le_mul_right (v^3) (show v^2+1 ≤ p from h)
    have hv' : 4^3 ≤ v^3 := Nat.pow_le_pow_left hv 3
    have ht : x+2 < p*v^3 := by nlinarith only [hh,hv',hx]
    exact ⟨ht.trans_le (by
      convert Nat.mul_le_mul_left (p*v) h.le using 1 <;> ring),ht⟩

end
end TupleTransfer.Lower.Collision
