import BitstringSieve.MixedSelectedFrequencies

/-!
Finite parts of KLOOSTERMAN_BOXES.md. The external trace-function
estimates and the passage to the asymptotic bounds are outside Lean.
-/
open Finset
namespace BitstringSieve.Mixed.KloostermanBoxes

/-- Open a square along the two columns, then sum the common row. -/
theorem gram {ι β : Type*} (I : Finset ι) (J : Finset β)
    (b : β → ℝ) (F : ι → β → ℝ) :
    (∑ i ∈ I, (∑ j ∈ J, b j * F i j)^2) =
      ∑ j ∈ J, ∑ l ∈ J, (b j * b l) * ∑ i ∈ I, F i j * F i l := by
  calc
    _ = ∑ i ∈ I, ∑ j ∈ J, ∑ l ∈ J, (b j * b l) * (F i j * F i l) := by
      refine sum_congr rfl fun i _ => ?_
      rw [sq, sum_mul]
      refine sum_congr rfl fun j _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun l _ => by ring
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun l _ => (mul_sum _ _ _).symm

/-- Cauchy twice removes arbitrary separated real weights. -/
theorem rectangle {ι β : Type*} (I : Finset ι) (J : Finset β)
    (a : ι → ℝ) (b : β → ℝ) (F : ι → β → ℝ) :
    (∑ i ∈ I, a i * ∑ j ∈ J, b j * F i j)^4 ≤
      (∑ i ∈ I, a i^2)^2 * (∑ j ∈ J, b j^2)^2 *
      ∑ j ∈ J, ∑ l ∈ J, (∑ i ∈ I, F i j * F i l)^2 := by
  have hc := sum_mul_sq_le_sq_mul_sq I a (fun i => ∑ j ∈ J, b j * F i j)
  have hc2 := pow_le_pow_left₀ (sq_nonneg _) hc 2
  rw [gram, mul_pow, ← pow_mul] at hc2
  rw [mul_assoc]
  refine hc2.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  have hs := sum_mul_sq_le_sq_mul_sq (J ×ˢ J)
    (fun p => b p.1 * b p.2) (fun p => ∑ i ∈ I, F i p.1 * F i p.2)
  rw [sum_product, sum_product, sum_product] at hs
  have hb : (∑ j ∈ J, ∑ l ∈ J, (b j * b l)^2) = (∑ j ∈ J, b j^2)^2 := by
    rw [sq, sum_mul]
    simp only [mul_sum, mul_pow]
  rw [hb] at hs
  exact hs

theorem corners {ι : Type*} (I : Finset ι) (f g : ι → ℝ) :
    (∑ i ∈ I, f i * g i)^2 =
       ∑ i ∈ I, ∑ l ∈ I, f i * g i * f l * g l := by
  rw [sq, sum_mul]
  simp only [mul_sum, mul_assoc]

/-- At the shared modulus both coefficients have the same unit multiplier.
Identical coefficient pairs force a determinant congruence. -/
theorem determinant {R : Type*} [CommRing R] (s t d e D E u : R)
    (hs : s*u = 1) (hx : s*e = t*E) (hy : -s*d = -t*D) :
    e*D = d*E := by
  have h : s*(e*D-d*E) = 0 := by linear_combination D*hx + E*hy
  apply sub_eq_zero.mp
  calc
    _ = u*(s*(e*D-d*E)) := by rw [← mul_assoc, mul_comm u, hs, one_mul]
    _ = 0 := by rw [h, mul_zero]

theorem local_left {R : Type*} [CommRing R] (k l d e : R) (hd : d = 0) :
    k*e-l*d = k*e := by simp [hd]

theorem local_right {R : Type*} [CommRing R] (k l d e : R) (he : e = 0) :
    k*e-l*d = -l*d := by simp [he]

/-- A collision across the two columns is a linear equation. -/
theorem exceptional_line {F : Type*} [Field F] (u v a b x y : F) (hb : b ≠ 0)
    (h : ∀ t : F, u*t+v*x = a*t+b*y) : u = a ∧ y = v*x/b := by
  have h0 := h 0
  have h1 := h 1
  constructor
  · linear_combination h1 - h0
  · apply (eq_div_iff hb).mpr
    linear_combination -h0

theorem square_part (v : ℕ) (hv : 2 ≤ v) : v ≤ 3*(v/2) := by omega

/-- The soft stratification dimensions for a fourth moment of size Q^20. -/
theorem dimensions : (20:ℤ)-2*3 = 16-2 ∧ (20:ℤ)-2*4 = 16-4 := by norm_num

/-- Logarithmic cost of the three strata at one prime. -/
theorem strata (s : ℝ) (hs : s ≤ 1/4) :
    1 ≤ 2-4*s ∧ 3/2-2*s ≤ 2-4*s := by constructor <;> linarith

/-- With d fixed in the gcd we can drop the multiple of d. -/
theorem shared_divisor (b d e k l : ℤ) (hd : b ∣ d) :
    b ∣ k*e-l*d ↔ b ∣ k*e := by
  constructor
  · intro hn
    simpa using dvd_add hn (dvd_mul_of_dvd_right hd l)
  · intro hn
    exact dvd_sub hn (dvd_mul_of_dvd_right hd l)

/-- Bound the geometric mean of the two remaining gcd factors. -/
theorem mean_gcd (x y z : ℝ) (hz : z^2 = x*y) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    2*z ≤ x+y := by
  nlinarith [sq_nonneg (x-y)]

theorem density (b a j k q : ℝ)
    (hb : 16/100 ≤ b) (ha : b-1/100 ≤ 2*a) (hj : 16/100 ≤ j)
    (hk : b-1/100 ≤ 4*k) (h1 : b-8/1000 ≤ q) (h2 : q ≤ b) :
    q-2*a ≤ 1/100 ∧ -j ≤ -150/1000 ∧ 2/1000-q ≤ -150/1000 ∧
    q-4*k ≤ 1/100 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem budget :
    (2:ℝ)/1000 + 1/100 - 150/1000 + 1/100 = -128/1000 ∧
    (30:ℝ)/16000 - 128/16000 + 4/1000 < -2/1000 ∧
    (18:ℝ)/10000 - 1/500 < 0 := by norm_num

/-- Logarithms in the original row sum where neither previous choice
already saves a power. k is the actual frequency, t the unsmoothed cap. -/
theorem row (h r t a k : ℝ)
    (ht : h+r = 1+t) (hu : t ≤ 1/11+1/2000) (hs : 4*r ≤ 3*h+6*t)
    (he : a ≤ h-r+2*t) (hc : 2*h-r-4*k ≤ a) (hk : k ≤ t) :
    16/100 < r-a ∧ r-a-1/100 < 2*a ∧ 16/100 < a+r-h ∧
    r-a-1/100 < 4*k ∧ 2*k+(a+r)/2-h < 18/10000 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem separate (h r t a k : ℝ) (hh : 1/2 ≤ h)
    (ht : h+r = 1+t) (hu : t ≤ 3/47+1/2000) (hs : 4*r ≤ 3*h+6*t)
    (he : a ≤ t+h/2+1/100000) (hc : 2*h-r-4*k ≤ a) (hk : k ≤ t) :
    16/100 < r-a ∧ r-a-1/100 < 2*a ∧ 16/100 < a+r-h ∧
    r-a-1/100 < 4*k ∧ 2*k+(a+r)/2-h < 18/10000 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem separate_cut (h r t : ℝ) (hr : 1/2 ≤ r) (ht : h+r = 1+t)
    (hu : t ≤ 3/47+1/2000) (hs : 4*r ≤ 3*h+6*t) :
    2*r/3 < t+h/2+1/100000 ∧ t+h/2+1/100000 < 3*r/4 := by
  constructor <;> linarith

theorem separate_long (h r t a : ℝ)
    (ht : h+r = 1+t) (hu : t ≤ 3/47+1/2000) (hs : 3*h+6*t < 4*r)
    (ha : r/2 ≤ a) (hb : a ≤ 2*r/3) :
    (h-r+2*t-(r-a) < 0 ∧ 4*t-a < 0) ∨
    (h-r+2*t-a < 0 ∧ 4*t-r < 0 ∧ 2*t+a-r < 0 ∧
     2*t+3*a-r-h < 0 ∧ 4*t+2*a-r-h < 0) := by
  by_cases hc : 4*t < a
  · left; constructor <;> linarith
  · right; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem limits (b : ℝ) :
    (2*b-1 ≤ 1/11+1/2000 ↔ b ≤ 6/11+1/4000) := by
  constructor <;> intro H <;> linarith

end BitstringSieve.Mixed.KloostermanBoxes
