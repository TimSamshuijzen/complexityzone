import BitstringSieve.AbsentDivisors

/-!
Large ternary parts and the reflected double hit.
See WIDE_DIVISORS.md for the analytic estimates.
-/

open Finset
namespace BitstringSieve.WideDivisors
open AbsentDivisors

variable {X Y u k m a b c d e p q r : ℕ}

/-- Fix the largest part e and test the remaining semiprime for divisibility. -/
theorem lift_pair {i j s : ℕ} (he : 0 < e) (h : a*b+i = k*e+j) :
    s ∣ k ↔ a*b+i ≡ j [MOD e*s] := by
  rw [mul_comm k e] at h
  exact lifted he h

/-- The factor on either side of the hyperbola is allowed to exceed e. -/
theorem cover (h : a ∈ choices X k (a*b)) (ht : k*e ≤ Y)
    (hm : a*b ≤ Y) (hy : Y ≤ X) (he : 0 < e) :
    X*e < a*Y ∧ a^2 < Y ∧ b < k := by
  obtain ⟨_,_,hl,ha⟩ := mem_choices.mp h
  have hp := Nat.pos_of_mul_pos_right (show 0 < a*k by omega)
  refine ⟨?_,ha.trans_le hm,?_⟩
  · exact ((Nat.mul_lt_mul_right he).mpr hl).trans_le
      ((mul_assoc a k e).le.trans (Nat.mul_le_mul_left _ ht))
  · exact (Nat.mul_lt_mul_left hp).mp ((hm.trans hy).trans_lt hl)

/-- A split qualifying for removal cannot have any long binary divisor,
including those at or below X^(2/5). -/
theorem no_hit (he : X^2 < e^5) (ht : k*e ≤ X) (hm : a*b ≤ X)
    (hab : a < b) (h : choices X k (a*b) = ∅) : a*k ≤ X := by
  by_contra! hlong
  have hea := (SwitchedSemiprimes.switch hm ht hlong hab).1
  have ha := Nat.pos_of_mul_pos_right (show 0 < a*k by omega)
  have hc : a ∈ choices X k (a*b) := by
    refine mem_choices.mpr ⟨dvd_mul_right a b, he.trans_le (Nat.pow_le_pow_left hea.le 5),
      hlong, ?_⟩
    rw [sq]
    exact (Nat.mul_lt_mul_left ha).mpr hab
  simp [h] at hc

/-- An ordered split specifies an extra modulus smaller than the two-thirds power. -/
theorem pair_cube (hc : 0 < c) (hd : c < d) (he : d < e) :
    (c*d)^3 < (c*d*e)^2 := by
  have h : c*d < e^2 := by
    rw [sq]
    exact Nat.mul_lt_mul_of_lt_of_lt (by omega) he
  have hd' : 0 < d := by omega
  rw [mul_pow (c*d) e, pow_succ (c*d) 2]
  exact (Nat.mul_lt_mul_left (by positivity : 0 < (c*d)^2)).mpr h

/-- This test on the middle prime of one triple excludes a second
hit on that triple when the two members exchange roles. -/
theorem middle (hc : 0 < c) (hd : c < d) (he : d < e)
    (hs : q^3*(c*d*e)^2 ≤ X^3) : q*(c*d) ≤ X := by
  by_contra! hh
  have hp := Nat.pow_lt_pow_left hh (by decide : 3 ≠ 0)
  rw [mul_pow] at hp
  exact (not_le.mpr hp) ((Nat.mul_le_mul_left _ (pair_cube hc hd he).le).trans hs)

/-- A sufficient condition requiring just the size bound Y, the roughness
threshold, and the largest part r of the first triple. -/
theorem safe_from_scale (hp : u+1 ≤ p) (hr : 0 < r)
    (ht : p*q*r ≤ Y) (hm : m ≤ Y) (hy : Y^5 ≤ ((u+1)*r)^3*X^3) :
    q^3*m^2 ≤ X^3 := by
  have hs : ((u+1)*r)*q ≤ Y := by
    rw [mul_right_comm]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right q hp)).trans ht
  apply le_of_mul_le_mul_left _ (by positivity : 0 < ((u+1)*r)^3)
  calc
    _ = (((u+1)*r)*q)^3*m^2 := by ring
    _ ≤ Y^3*Y^2 := Nat.mul_le_mul (Nat.pow_le_pow_left hs _) (Nat.pow_le_pow_left hm _)
    _ = Y^5 := by ring
    _ ≤ _ := hy

/-- The least part of the opposite ordered triple never gives a hit. -/
theorem least (hp : 0 < p) (hpq : p < q) (hqr : q < r)
    (ht : p*q*r ≤ X) (hc : c < d) (hd : d < e) (hm : c*d*e ≤ X) :
    c*(p*q) ≤ X := by
  apply middle hp hpq hqr
  have hs : c^3 ≤ X := by
    rw [pow_succ c 2, sq]
    exact (Nat.mul_le_mul (Nat.mul_le_mul (le_refl c) hc.le)
      (by omega : c ≤ e)).trans hm
  exact (Nat.mul_le_mul hs (Nat.pow_le_pow_left ht 2)).trans_eq (by ring)

/-- The three candidate binary divisors of a balanced triple are its primes. -/
def load (X k c d e : ℕ) : ℕ :=
  (if X < c*k then 1 else 0) + (if X < d*k then 1 else 0) + (if X < e*k then 1 else 0)

/-- The compensating charge is needed exactly when the middle prime hits. -/
theorem double_iff (hp : 0 < p) (hpq : p < q) (hqr : q < r)
    (ht : p*q*r ≤ X) (hcd : c < d) (hde : d < e) (hm : c*d*e ≤ X) :
    load X (p*q) c d e = 2 ↔ X < d*(p*q) := by
  have hc := least hp hpq hqr ht hcd hde hm
  have hd := Nat.mul_le_mul_right (p*q) hde.le
  unfold load
  split_ifs <;> omega

/-- All three primes marked in the estimate of reverse doubles lie between
X/d² and d. The endpoints below suffice by the ordering. -/
theorem reverse_interval (hqr : q < r)
    (ht : p*q*r ≤ X) (hh : X < d*(p*q)) : X < p*d^2 ∧ r < d := by
  have hr : r < d := by
    rw [mul_comm d] at hh
    exact Nat.lt_of_mul_lt_mul_left (ht.trans_lt hh)
  refine ⟨hh.trans_le ?_,hr⟩
  calc
    d*(p*q) = p*(d*q) := by ring
    _ ≤ p*d^2 := by rw [sq]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hqr.trans hr).le)

/-- Only remove the unit when the middle prime also passes the reverse test. -/
def charge (X p q r m K : ℕ) : ℕ :=
  if X^2 < r^5 ∧ choices X (p*q) m = ∅ ∧ q*K ≤ X then 0 else 1

theorem ordered (hpq : p < q) (hqr : q < r) (hr : r < p*q)
    (ht : p*q*r ≤ X) (hc : 0 < c) (hcd : c < d) (hde : d < e)
    (hm : c*d*e ≤ X) (her : e ≤ r) :
    load X (p*q) c d e + load X (c*d) p q r ≤
      charge X p q r (c*d*e) (c*d) + charge X c d e (p*q*r) (p*q) := by
  have he : e*(p*q) ≤ X := by
    rw [mul_comm]
    exact (Nat.mul_le_mul_left _ her).trans ht
  have hd := (Nat.mul_le_mul_right (p*q) hde.le).trans he
  have hc' := (Nat.mul_le_mul_right (p*q) hcd.le).trans hd
  have hp' := least hc hcd hde hm hpq hqr ht
  have hq : (if X < q*(c*d) then 1 else 0) ≤ charge X p q r (c*d*e) (c*d) := by
    unfold charge
    split_ifs <;> omega
  have hr' : (if X < r*(c*d) then 1 else 0) ≤ charge X c d e (p*q*r) (p*q) := by
    unfold charge
    split_ifs with h h' <;> try omega
    rw [mul_comm (p*q) r] at h' ht
    exact (not_le.mpr h (no_hit h'.1 hm ht hr h'.2.1)).elim
  simp only [load,if_neg (not_lt.mpr hc'),if_neg (not_lt.mpr hd),
    if_neg (not_lt.mpr he),if_neg (not_lt.mpr hp'),zero_add]
  exact Nat.add_le_add hq hr'

/-- Simultaneous savings on the two orientations. -/
theorem reflected (hp : 0 < p) (hpq : p < q) (hqr : q < r) (hr : r < p*q)
    (ht : p*q*r ≤ X) (hc : 0 < c) (hcd : c < d) (hde : d < e) (he : e < c*d)
    (hm : c*d*e ≤ X) :
    load X (p*q) c d e + load X (c*d) p q r ≤
      charge X p q r (c*d*e) (c*d) + charge X c d e (p*q*r) (p*q) := by
  rcases le_total e r with h|h
  · exact ordered hpq hqr hr ht hc hcd hde hm h
  · rw [add_comm,add_comm (charge _ _ _ _ _ _)]
    exact ordered hcd hde he hm hp hpq hqr ht h

/-- Sufficient test requiring only the size of the neighbor, given its ordering. -/
theorem scale_credit (hp : u+1 ≤ p) (hr : 0 < r)
    (ht : p*q*r ≤ Y) (hm : c*d*e ≤ Y) (hy : Y^5 ≤ ((u+1)*r)^3*X^3)
    (hc : 0 < c) (hcd : c < d) (hde : d < e)
    (hcut : X^2 < r^5) (hz : choices X (p*q) (c*d*e) = ∅) :
    charge X p q r (c*d*e) (c*d) = 0 := by
  exact if_pos ⟨hcut,hz,middle hc hcd hde (safe_from_scale hp hr ht hm hy)⟩

/-- Uniform estimates for an arbitrary selection of largest factors control
the number of individual factors with too few missing divisors. -/
theorem exceptional {ι : Type*} (T : Finset ι) (supply cost missing target : ι → ℝ)
    (margin error : ℝ)
    (hl : ∀ A ⊆ T, (∑ i ∈ A, (target i + cost i + margin)) - error ≤ ∑ i ∈ A, supply i)
    (hu : ∀ i ∈ T, supply i ≤ missing i + cost i) :
    ((T.filter fun i => missing i < target i).card : ℝ) * margin ≤ error := by
  let A := T.filter fun i => missing i < target i
  have hs : A ⊆ T := filter_subset _ _
  have hh : ∑ i ∈ A, supply i ≤ ∑ i ∈ A, (target i + cost i) := by
    refine sum_le_sum fun i hi => ?_
    exact (hu i (hs hi)).trans (add_le_add_right (mem_filter.mp hi).2.le _)
  have he := hl A hs
  rw [sum_add_distrib, sum_const, nsmul_eq_mul] at he
  change (A.card : ℝ) * margin ≤ error
  linarith only [hh,he]

/-- Divide the cost by a positive lower bound for the supply before
subtracting it, so no upper bound for the supply is needed. -/
theorem retained {mass loss missed c h w : ℝ}
    (hu : mass ≤ missed + loss) (hl : c*w ≤ mass) (hh : loss ≤ h*w)
    (hc : 0 < c) (hp : 0 ≤ h) :
    (c-h)*w ≤ missed ∧ (1-h/c)*mass ≤ missed := by
  constructor
  · linarith
  have ht := mul_le_mul_of_nonneg_left hl hp
  rw [sub_mul, one_mul, div_mul_eq_mul_div, sub_le_comm, le_div_iff₀ hc]
  nlinarith only [ht,mul_le_mul_of_nonneg_right hu hc.le,mul_le_mul_of_nonneg_right hh hc.le]

end BitstringSieve.WideDivisors
