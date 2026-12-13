import BitstringSieve.MixedKloostermanBoxes

/-!
Prime squares in the Kloosterman rectangle. See PRIME_SQUARES.md.
The elementary identities use a square-zero increment, as in ZMod (p^2).
-/
open Finset
namespace BitstringSieve.Mixed.PrimeSquares

theorem square_zero (p : ℕ) : (p : ZMod (p^2))^2 = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_self]

theorem inverse_lift {R : Type*} [CommRing R] (x v t : R)
    (hx : x*v = 1) (ht : t^2 = 0) : (x+t)*(v-t*v^2) = 1 := by
  linear_combination (1-t*v)*hx - v^2*ht

theorem phase_lift {R : Type*} [CommRing R] (x v t z : R) :
    (x+t)+z*(v-t*v^2) = x+z*v+t*(1-z*v^2) := by ring

theorem phase_at_root {R : Type*} [CommRing R] (x v z : R)
    (hx : x*v = 1) (hz : x^2 = z) : x+z*v = 2*x := by
  linear_combination x*hx - v*hz

theorem root_lift {R : Type*} [CommRing R] (x w t y : R)
    (hw : 2*x*w = 1) (ht : t^2 = 0) :
    (x+t*y*w)^2 = x^2+t*y := by
  linear_combination t*y*hw + y^2*w^2*ht

theorem total_lift {R ι : Type*} [CommRing R] (I : Finset ι)
    (x a : ι → R) (t : R) :
    (∑ i ∈ I, (x i + t*a i)) = ∑ i ∈ I, x i + t*∑ i ∈ I, a i := by
  rw [sum_add_distrib, mul_sum]

/-- At a noncritical slope there is exactly one lift solving the last digit. -/
theorem one_lift {F : Type*} [Field F] (b c : F) (hc : c ≠ 0) :
    ∃! t, b+t*c = 0 := by
  refine ⟨-b/c, ?_, ?_⟩
  · change b+(-b/c)*c = 0
    rw [div_mul_cancel₀ _ hc]; ring
  · intro t h
    apply (eq_div_iff hc).mpr
    linear_combination h

/-- Summing the prime-square Ramanujan weights over the p lifts. -/
theorem lift_sum {ι : Type*} (I : Finset ι) (P : ι → Prop) [DecidablePred P]
    (p : ℤ) (hp : (I.card : ℤ) = p) :
    (∑ t ∈ I, ((if P t then p^2 else 0)-p)) =
      p^2*((I.filter P).card-1 : ℤ) := by
  rw [sum_sub_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul,
    nsmul_eq_mul, hp]
  ring

theorem lift_cases (p : ℤ) :
    p^2*(1-1) = 0 ∧ p^2*(0-1) = -p^2 ∧ p^2*(p-1) = p^3-p^2 := by
  refine ⟨by ring, by ring, by ring⟩

theorem distinct_roots {F : Type*} [Field F] (x t y z r s : F)
    (ht : t ≠ 0) (hy : y ≠ z) (hr : r^2 = x+y*t) (hs : s^2 = x+z*t) :
    r+s ≠ 0 := by
  intro h
  have H : (y-z)*t = 0 := by linear_combination (r-s)*h - hr + hs
  exact hy (sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_right ht))

/-- Eliminate two roots in a common row. The others have signed sum g. -/
theorem eliminate {R : Type*} [CommRing R] (x t y z r s g : R)
    (hr : r^2 = x+y*t) (hs : s^2 = x+z*t) (hg : g = -(r+s)) :
    4*g^2*x = g^4 - 2*(y+z)*t*g^2 + (y-z)^2*t^2 := by
  rw [hg]
  have h : (y-z)*t = (r+s)*(r-s) := by linear_combination hs - hr
  rw [← mul_pow, h]
  linear_combination -2*(r+s)^2*hr - 2*(r+s)^2*hs

/-- The derivative of the sum in the common row forces the derivative
of its shared parameter to vanish. -/
theorem critical_value {F : Type*} [Field F] (r s u v z : F)
    (hn : r+s ≠ 0) (hu : r*u = 1) (hv : s*v = 1)
    (hz : z*(u+v) = 0) : z = 0 := by
  have h : z*(r+s) = 0 := by linear_combination r*s*hz - z*s*hu - z*r*hv
  exact (mul_eq_zero.mp h).resolve_right hn

/-- Each nonconstant last digit gives zero after summing the signed
weights of the p lifts. -/
theorem digit_balance {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (b c : F) (hc : c ≠ 0) (p : ℤ) (hp : (Fintype.card F : ℤ) = p) :
    (∑ t : F, ((if b+t*c = 0 then p^3 else 0)-p^2)) = 0 := by
  obtain ⟨x, hx, he⟩ := one_lift b c hc
  have H (t : F) : b+t*c = 0 ↔ t = x := ⟨fun h => he t h, by rintro rfl; exact hx⟩
  simp [H, sum_sub_distrib, nsmul_eq_mul, hp]
  ring

/-- Distinct columns suffice for cancellation in just one row digit. -/
theorem row_balance {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (x t y z r s u v a b : F) (ht : t ≠ 0) (hy : y ≠ z)
    (hr : r^2 = x+y*t) (hs : s^2 = x+z*t)
    (hu : r*u = 1) (hv : s*v = 1) (ha : a ≠ 0)
    (p : ℤ) (hp : (Fintype.card F : ℤ) = p) :
    (∑ i : F, ((if b+i*(a*(u+v)) = 0 then p^3 else 0)-p^2)) = 0 := by
  apply digit_balance _ _ _ p hp
  exact fun h => ha (critical_value r s u v a
    (distinct_roots x t y z r s ht hy hr hs) hu hv h)

/-- The only surviving pattern has opposite signs along every edge. -/
theorem alternating {F : Type*} [Field F] (a b c d : F) :
    (a+b = 0 ∧ c+d = 0 ∧ a+c = 0 ∧ b+d = 0) ↔
      (b = -a ∧ c = -a ∧ d = a) := by
  constructor
  · rintro ⟨h, i, j, _⟩
    exact ⟨by linear_combination h, by linear_combination j, by linear_combination i-j⟩
  · rintro ⟨rfl, rfl, rfl⟩
    simp

theorem forced_rows (bad free total : ℕ) (hb : bad ≤ 4)
    (ht : total = 2*(4-bad)) (hf : 2*free ≤ total) :
    4 ≤ bad+(total-free) := by omega

theorem square_strata (s : ℝ) (hs : s ≤ 1/4) :
    3-2*s ≤ 4-8*s+1/2 ∧ 4-8*s ≤ 4-8*s+1/2 := by
  constructor <;> linarith

/-- A second use of Cauchy on the disjoint column classes. -/
theorem class_cauchy {ι : Type*} (I : Finset ι) (a b : ι → ℝ)
    (h : ∀ i ∈ I, 0 ≤ a i) :
    (∑ i ∈ I, Real.sqrt (a i)*b i)^2 ≤ (∑ i ∈ I, a i) * ∑ i ∈ I, (b i)^2 := by
  have H := sum_mul_sq_le_sq_mul_sq I (fun i => Real.sqrt (a i)) b
  rw [sum_congr (s₂ := I) rfl (fun i hi => Real.sq_sqrt (h i hi))] at H
  exact H

/-- The sole costly local pattern outside the cubefull part. -/
theorem local_cost (m u n g e : ℕ)
    (hg : g ≤ n) (he : 2*e ≤ u) (hm : 1 ≤ m)
    (hb : 1 ≤ u+n) (hex : ¬ (m = 2 ∧ u = 0 ∧ n = 1)) :
    5*m+4*u+8*g+e ≤ 15*(u+n) + (if 3 ≤ m then 5*m else 0) := by
  split <;> omega

theorem exceptional_cost : 5*(2:ℕ)+8*1 = 15*1+3 := by decide

theorem outside_cost (u n g e : ℕ)
    (hg : g ≤ n) (he : 2*e ≤ u) (h : 2 ≤ u ∨ (1 ≤ u ∧ 1 ≤ n)) :
    4*u+8*g+e+16 ≤ 15*(u+n) := by omega

/-- In logs, the sixteen-fold cost of the old selected bound, with
the moment correction. Here H=X^h, R=X^r, A=X^a, K=X^k. -/
noncomputable def loss (h r a k : ℝ) : ℝ :=
  16*(2*k+(a+r)/2-h) + max 0 (r-3*a) + max 0 (r-a-4*k) -
    min (r-a) (a+r-h)

theorem loss_mono (h r a b k t : ℝ) (ha : a ≤ b) (hk : k ≤ t) :
    loss h r a k ≤ loss h r b t := by
  unfold loss
  have h1 : max 0 (r-3*a) ≤ max 0 (r-3*b)+3*(b-a) := by
    apply max_le <;> linarith [le_max_left (0:ℝ) (r-3*b), le_max_right (0:ℝ) (r-3*b)]
  have h2 : max 0 (r-a-4*k) ≤ max 0 (r-b-4*t)+(b-a)+4*(t-k) := by
    apply max_le <;> linarith [le_max_left (0:ℝ) (r-b-4*t), le_max_right (0:ℝ) (r-b-4*t)]
  have h3 : min (r-b) (b+r-h) ≤ min (r-a) (a+r-h)+(b-a) := by
    rw [← min_add_add_right]
    apply le_min <;> linarith [min_le_left (r-b) (b+r-h), min_le_right (r-b) (b+r-h)]
  linarith

theorem row_endpoint (h r t : ℝ) (ht : h+r = 1+t) (hu : t < 1/10)
    (hs : 4*r ≤ 3*h+6*t) (hc : h ≤ 6*t) :
    loss h r (h-r+2*t) t = 46*t-8*h := by
  unfold loss
  rw [max_eq_left (by linarith : r-3*(h-r+2*t) ≤ 0),
      max_eq_left (by linarith : r-(h-r+2*t)-4*t ≤ 0),
      min_eq_right (by linarith : (h-r+2*t)+r-h ≤ r-(h-r+2*t))]
  ring

theorem uniform (h r t : ℝ) (ht : h+r = 1+t) (hu : t < 16/169)
    (hs : 4*r ≤ 3*h+6*t) : 46*t-8*h < 0 := by linarith

theorem comparable (b : ℝ) (hb : b < 23/42) :
    46*(2*b-1)-8*b < 0 := by linarith

theorem separate_endpoint (h r t : ℝ) (ht : h+r = 1+t)
    (hs : 4*r ≤ 3*h+6*t) (hc : 2*h-r-4*t ≤ t+h/2) :
    loss h r (t+h/2) t = 7+48*t-37*h/2 := by
  unfold loss
  rw [max_eq_left (by linarith : r-3*(t+h/2) ≤ 0),
      max_eq_left (by linarith : r-(t+h/2)-4*t ≤ 0),
      min_eq_left (by linarith : r-(t+h/2) ≤ (t+h/2)+r-h)]
  linarith

theorem separate (h r t : ℝ) (ht : h+r = 1+t) (hu : t < 25/373)
    (hs : 4*r ≤ 3*h+6*t) : 7+48*t-37*h/2 < 0 := by linarith

theorem separate_free (h r t : ℝ) (hr : 1/2 ≤ r) (ht : h+r = 1+t)
    (hu : t < 25/373) (hs : 4*r ≤ 3*h+6*t) :
    2*r/3 ≤ t+h/2 ∧ t+h/2 < 3*r/4 := by
  constructor <;> linarith

theorem separate_long (h r t a : ℝ) (ht : h+r = 1+t)
    (hu : t < 25/373) (hs : 3*h+6*t < 4*r) (ha : r/2 ≤ a) (hb : a ≤ 2*r/3) :
    (h-r+2*t-(r-a) < 0 ∧ 4*t-a < 0) ∨
    (h-r+2*t-a < 0 ∧ 4*t-r < 0 ∧ 2*t+a-r < 0 ∧
     2*t+3*a-r-h < 0 ∧ 4*t+2*a-r-h < 0) := by
  by_cases hc : 4*t < a
  · left; constructor <;> linarith
  · right; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

end BitstringSieve.Mixed.PrimeSquares
