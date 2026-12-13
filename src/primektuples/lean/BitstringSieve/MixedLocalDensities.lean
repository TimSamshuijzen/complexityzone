import BitstringSieve.MixedLiftVariance

/-!
Finite algebra for LOCAL_DENSITIES.md. In particular these lemmas
record the prime shared by just one denominator, preservation of a
nonzero frequency, and the exponent margins in the three applications.
-/
open Finset
namespace BitstringSieve.Mixed.LocalDensities

/-- Adjoining a signed fraction k/d to a reduced fraction u/v. -/
theorem append_fraction (u v k d : ℚ) (hv : v ≠ 0) (hd : d ≠ 0) :
    u/v + k/d = (u*d+k*v)/(v*d) := by
  field_simp

/-- A prime shared by the new denominator and numerator divides k*v. -/
theorem shared (u d k v p : ℤ) (hd : p ∣ d) (hc : p ∣ u*d+k*v) :
    p ∣ k*v := by
  simpa using dvd_sub hc (dvd_mul_of_dvd_right hd u)

/-- Any common divisor of u and the removed factor divides k if u,v
admit a Bezout relation. This also covers negative u and k. -/
theorem common_divisor (u d k v a b g t : ℤ)
    (huv : a*u+b*v = 1) (hg : g ∣ u*d+k*v) (ht : t ∣ g) (hu : t ∣ u) :
    t ∣ k := by
  have H : t ∣ k*v := by
    simpa using dvd_sub (ht.trans hg) (dvd_mul_of_dvd_left hu d)
  have he : k = (a*k)*u + b*(k*v) := by linear_combination -k * huv
  rw [he]
  exact dvd_add (dvd_mul_of_dvd_right hu _) (dvd_mul_of_dvd_right H _)

/-- Quotients on the same progression have an exact spacing relation. -/
theorem spacing (u k v g d e r s : ℤ)
    (hd : u*d+k*v = g*r) (he : u*e+k*v = g*s) :
    g*(r-s) = u*(d-e) := by linear_combination he - hd

/-- A prime dividing just one denominator forces its own signed numerator. -/
theorem forced (p c k n : ℕ) (hp : p.Prime) (hc : ¬ p ∣ c)
    (hd : p ∣ n) (h : p ∣ k*c+n) : p ∣ k :=
  (LiftVariance.common_prime p k n c hp hd h).resolve_right hc

/-- Normalize the cleared numerator by the unit part of the denominator
product. The t_i stand for the factors remaining after x_i is removed. -/
theorem normalize {R ι : Type*} [CommRing R] (I : Finset ι) (D : R)
    (a x t y : ι → R) (hx : ∀ i ∈ I, x i * t i = D)
    (hy : ∀ i ∈ I, y i * x i = 1) :
    (∑ i ∈ I, a i * t i) = D * ∑ i ∈ I, a i * y i := by
  rw [mul_sum]
  refine sum_congr rfl fun i hi => ?_
  calc
    _ = a i * t i * (y i * x i) := by rw [hy i hi, mul_one]
    _ = _ := by rw [← hx i hi]; ring

/-- In the component modulo w the local character contributes zero,
so the other frequency remains nonzero. -/
theorem crt_nonzero {R : Type*} [CommRing R] (z L Li r ri : R)
    (hz : z ≠ 0) (hl : L*Li = 1) (hr : r*ri = 1) :
    L*z*r ≠ 0 := by
  intro he
  have h : (L*z*r)*(ri*Li) = z := by
    calc
      _ = z * (L*Li) * (r*ri) := by ring
      _ = z := by rw [hl, hr, mul_one, mul_one]
  rw [he, zero_mul] at h
  exact hz h.symm

/-- A real shift in the phase only translates the interval for the product. -/
theorem shifted_product (x t b T A : ℝ) (hx : 0 < x) (ha : x ≤ 2*A)
    (hs : |t+b/x| ≤ T) : |x*t+b| ≤ 2*A*T := by
  have he : x*t+b = x*(t+b/x) := by field_simp; ring
  rw [he, abs_mul, abs_of_pos hx]
  exact mul_le_mul ha hs (abs_nonneg _) (hx.le.trans ha)

/-- Allocate the square root of the local weight to each factor. -/
theorem local_sizes (A K d r t : ℝ) (hr : 0 < r) (hd : r ≤ d)
    (hu : 1 ≤ r) (ha : d ≤ A) (ht : 0 ≤ t) (ht' : t^2 = d*r)
    (hk : 0 ≤ K) :
    t*(A/d+K/r) ≤ A+K*Real.sqrt A := by
  have hd0 := hr.trans_le hd
  have ht1 : t ≤ d := by nlinarith [mul_le_mul_of_nonneg_left hd hd0.le]
  have ht2 : t ≤ Real.sqrt A * r := by
    have H := mul_le_mul_of_nonneg_right ha hr.le
    have h2 : (Real.sqrt A*r)^2 = A*r^2 := by
      rw [mul_pow, Real.sq_sqrt (hd0.le.trans ha)]
    have h3 : 0 ≤ Real.sqrt A*r := by positivity
    nlinarith [mul_le_mul_of_nonneg_left (show r ≤ r^2 by nlinarith) (hd0.le.trans ha)]
  rw [mul_add, ← mul_div_assoc, ← mul_div_assoc]
  apply add_le_add
  · rw [div_le_iff₀ hd0]; nlinarith [mul_le_mul_of_nonneg_right ht1 (hd0.le.trans ha)]
  · rw [div_le_iff₀ hr]; nlinarith [mul_le_mul_of_nonneg_right ht2 hk]

/-- At each prime the singleton correction cancels the linear term. -/
theorem local_sum (t B n : ℝ) (ht : t ≠ 1) :
    B - 1 - n*t/(1-t) + n*t^2/(1-t) = B-1-n*t := by
  have h : 1-t ≠ 0 := sub_ne_zero.mpr (Ne.symm ht)
  field_simp
  ring

/-- The factor 1/S is no larger than the exact-equality term, in logs. -/
theorem inverse_scale (q a k j : ℝ) (hj : 1 ≤ j) (hk : k ≤ a) :
    q-k-(2*j-1)*a ≤ q-j*(a+k) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hj) (sub_nonneg.mpr hk)]

/-- Re-pair the Type I convolution at the cube root. -/
theorem regroup (a b c : ℝ) (ha : a ≤ 1/3) (hb : b ≤ 1/3) (hc : c ≤ 1/3)
    (ht : 2/3 < c+a+b) : 1/3 < c+a ∧ c+a ≤ 2/3 := by
  constructor <;> linarith

/-- Comparable moduli. The independent factor is on the shorter side. -/
theorem comparable (a k : ℝ) (ha : 1/3 ≤ a) (hb : a ≤ 1/2) (hk : k < 1/6) :
    2*k-a < 0 ∧ 4*k-1 < 0 ∧ 2*k+a-1 < 0 ∧ 2*k+3*a-2 < 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- The two methods overlap for a longer independent factor. -/
theorem overlap (a k : ℝ) (ha : 1/2 ≤ a) (hb : a ≤ 2/3) (hk : k < 1/7) :
    (2*k-(1-a) < 0 ∧ 4*k-a < 0) ∨
    (2*k-a < 0 ∧ 4*k-1 < 0 ∧ 2*k+a-1 < 0 ∧ 2*k+3*a-2 < 0) := by
  by_cases h : 4/7 ≤ a
  · left; constructor <;> linarith
  · right; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem short_sixth (a k : ℝ) (ha : 1/4 ≤ a) (hb : a ≤ 1/3) (hk : k < 1/6) :
    3*k-2*a < 0 ∧ 6*k-1 < 0 ∧ 2*k+a-1 < 0 ∧ 2*k+5*a-2 < 0 ∧
    6*k-a-1 < 0 ∧ 6*k+3*a-2 < 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- In a short local box, the pointwise bound saves K / sqrt A
relative to A after paying the local density. -/
theorem short_box (A K d r x y : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hk : 0 ≤ K) (hd : 0 ≤ d) (hr : 0 ≤ r)
    (hdx : d*x = A) (hry : r*y = K)
    (hx' : x ≤ 2*K) (hy' : y ≤ K) (hd' : d ≤ 2*A) (hr' : r ≤ 2*K) :
    d*r*(x+y)^2 ≤ 12*A*K^2 := by
  have ha : 0 ≤ A := hdx ▸ mul_nonneg hd hx
  have h1 : d*r*x^2 ≤ 4*A*K^2 := by
    calc
      _ = A*(r*x) := by rw [← hdx]; ring
      _ ≤ A*((2*K)*(2*K)) := mul_le_mul_of_nonneg_left
          (mul_le_mul hr' hx' hx (by positivity)) ha
      _ = _ := by ring
  have h2 : d*r*y^2 ≤ 2*A*K^2 := by
    calc
      _ = (d*y)*K := by rw [← hry]; ring
      _ ≤ ((2*A)*K)*K := mul_le_mul_of_nonneg_right
          (mul_le_mul hd' hy' hy (by positivity)) hk
      _ = _ := by ring
  nlinarith [mul_nonneg (mul_nonneg hd hr) (sq_nonneg (x-y))]

theorem uniform_free (h r k : ℝ) (hr : 1/2 ≤ r) (hu : h+r ≤ 1+1/14)
    (hl : 1/2 ≤ h) (hk : k < 1/14) :
    2*k-h < 0 ∧ k+h/2-5*r/7 < 0 := by
  constructor <;> linarith

theorem uniform_fourth (h r a k : ℝ) (hr : 1/2 ≤ r) (hu : h+r ≤ 1+1/14)
    (hl : 1/2 ≤ h) (hk : k < 1/14) (ha : 3/14 ≤ a) (hb : a ≤ r/2) :
    h-r+2*k-a < 0 ∧ 4*k-r < 0 ∧ 2*k+a-r < 0 ∧ 2*k+3*a-r-h < 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem uniform_sixth (h r a k : ℝ) (hr : 1/2 ≤ r) (hu : h+r ≤ 1+1/14)
    (hk : k < 1/14) (hf : k ≤ h+r-1) (ha : 2*r/7 ≤ a) (hb : a ≤ 3/14) :
    h-r+3*k-2*a < 0 ∧ 6*k-r < 0 ∧ 4*k+a-r < 0 ∧ 3*k+4*a-r-h < 0 ∧
    7*k-r < 0 ∧ 6*k+3*a-r-h < 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem limits (b : ℝ) :
    (2*b-1 < b/7 ↔ b < 7/13) ∧ (2*b-1 < b/6 ↔ b < 6/11) := by
  constructor <;> constructor <;> intro h <;> linarith

end BitstringSieve.Mixed.LocalDensities
