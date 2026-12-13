import BitstringSieve.MixedPhaseZero

/-!
Finite steps for PRIME_COSETS.md. The height counts, trace estimates and
asymptotic deductions are analytic arguments outside this file.
-/
open Finset
namespace BitstringSieve.Mixed.PrimeCosets

/-- Count all pairs of short elements by their quotient in the subgroup.
The pointwise bound on a fibre comes from a two-dimensional lattice. -/
theorem short_pairs {G : Type*} [Group G] [DecidableEq G]
    (H F : Finset G) (h : ∀ a ∈ F, ∀ b ∈ F, a / b ∈ H)
    (w : G → ℝ) (u v : ℝ)
    (hb : ∀ g ∈ H, (∑ _x ∈ (F ×ˢ F).filter (fun x => x.1 / x.2 = g), (1:ℝ))
      ≤ u + v*w g) :
    (F.card : ℝ)^2 ≤ H.card*u + v*(∑ g ∈ H, w g) := by
  have he : (∑ g ∈ H, ∑ _x ∈ (F ×ˢ F).filter (fun x => x.1 / x.2 = g), (1:ℝ)) =
      (F.card : ℝ)^2 := by
    simp only [sum_filter]
    rw [sum_comm]
    calc
      _ = ∑ _x ∈ F ×ˢ F, (1:ℝ) := by
        refine sum_congr rfl fun x hx => ?_
        obtain ⟨ha,hb'⟩ := mem_product.mp hx
        simp [h _ ha _ hb']
      _ = _ := by simp [sq]
  rw [← he]
  simpa only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul] using sum_le_sum hb

/-- A shell has both a cardinality cap and a bound from short pairs.
Here a*b bounds the square of the smaller of the two scale terms. -/
theorem balance (x a b c : ℝ) (hx : 0 ≤ x) (hb : 0 ≤ b)
    (h₁ : x ≤ a) (h₂ : x ≤ b+c) : x^2 ≤ 2*(a*b+c^2) := by
  have hp := mul_le_mul_of_nonneg_right h₁ hb
  have hq := mul_le_mul_of_nonneg_left h₂ hx
  nlinarith [sq_nonneg (x-c)]

/-- Absorb the square root of the unknown harmonic sum. -/
theorem absorb (w a b : ℝ) (hw : 0 ≤ w) (h : w ≤ a*Real.sqrt w + b) :
    w ≤ a^2 + 2*b := by
  nlinarith [Real.sq_sqrt hw, sq_nonneg (a-Real.sqrt w)]

/-- Interpolate the projection variance with the pointwise fibre bound.
The center need not be the true mean of the restricted sample. -/
theorem fourth_fibres {ι : Type*} (I : Finset ι) (f : ι → ℝ) (m B : ℝ)
    (hb : ∀ i ∈ I, |f i-m| ≤ B) :
    (∑ i ∈ I, f i^4) ≤ 8*(I.card*m^4 + B^2*∑ i ∈ I, (f i-m)^2) := by
  have he : (I.card : ℝ)*m^4 = ∑ _i ∈ I, m^4 := by simp
  rw [he, mul_sum, ← sum_add_distrib, mul_sum]
  refine sum_le_sum fun i hi => ?_
  have h := pow_le_pow_left₀ (abs_nonneg _) (hb i hi) 2
  rw [sq_abs] at h
  have hh := mul_le_mul_of_nonneg_right h (sq_nonneg (f i-m))
  have hs : (f i)^2 ≤ 2*(m^2+(f i-m)^2) := by nlinarith [sq_nonneg (f i-2*m)]
  have hs' := pow_le_pow_left₀ (sq_nonneg _) hs 2
  nlinarith [sq_nonneg (m^2-(f i-m)^2)]

/-- Both sides of a prescribed translation have the same squared mass. -/
theorem coset_shift {ι : Type*} [Fintype ι] (f : ι → ℝ) (σ : Equiv.Perm ι) :
    (∑ i, f i*f (σ i)) ≤ ∑ i, f i^2 := by
  have h := sum_nonneg (s := univ) (fun i _ => sq_nonneg (f i-f (σ i)))
  have he : (∑ i, f (σ i)^2) = ∑ i, f i^2 := Equiv.sum_comp σ (fun i => f i^2)
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, he, mul_assoc, ← mul_sum] at h
  linarith

/-- The nonzero cosets can be centered on either side of the pairing. -/
theorem center {ι : Type*} (I : Finset ι) (A S : ι → ℝ) (a s : ℝ)
    (hs : ∑ i ∈ I, S i = I.card*s) :
    (∑ i ∈ I, (A i-a)*(S i-s)) = ∑ i ∈ I, A i*(S i-s) := by
  simp only [sub_mul, sum_sub_distrib, ← mul_sum, hs, sum_const, nsmul_eq_mul,
    sub_self, mul_zero, sub_zero]

/-- Uniform control of any selected portion of the centered sum. -/
theorem sparse {ι : Type*} (I : Finset ι) (A S : ι → ℝ) (a s M L : ℝ)
    (ha : ∀ i ∈ I, |A i-a| ≤ M) (hs : ∀ i ∈ I, |S i-s| ≤ L) :
    (∑ i ∈ I, |(A i-a)*(S i-s)|) ≤ I.card*(M*L) := by
  have h : (I.card : ℝ)*(M*L) = ∑ _i ∈ I, M*L := by simp
  rw [h]
  refine sum_le_sum fun i hi => ?_
  rw [abs_mul]
  exact mul_le_mul (ha i hi) (hs i hi) (abs_nonneg _) ((abs_nonneg _).trans (ha i hi))

/-- The variance forced by integer occupancies. The consecutive numbers
m and m+1 straddle the mean. -/
theorem integer_variance {ι : Type*} (I : Finset ι) (s : ι → ℤ) (m : ℤ)
    (b : ℝ) (h : ∑ i ∈ I, (s i : ℝ) = I.card*b) :
    I.card*((b-m)*(m+1-b)) ≤ ∑ i ∈ I, ((s i : ℝ)-b)^2 := by
  have h₀ : 0 ≤ ∑ i ∈ I, ((s i : ℝ)-m)*(s i-m-1 : ℝ) := by
    refine sum_nonneg fun i hi => ?_
    rcases le_or_gt (s i) m with h₁ | h₁
    · have h₂ : (s i : ℝ) ≤ m := by exact_mod_cast h₁
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · have h₂ : (m : ℝ)+1 ≤ s i := by exact_mod_cast (show m+1 ≤ s i by omega)
      exact mul_nonneg (by linarith) (by linarith)
  have he : ∀ i, ((s i : ℝ)-b)^2 = ((s i : ℝ)-m)*(s i-m-1 : ℝ) +
      (1+2*(m:ℝ)-2*b)*(s i-b : ℝ) + (b-m)*(m+1-b) := by intro i; ring
  simp_rw [he, sum_add_distrib, ← mul_sum, sum_sub_distrib, h, sum_const, nsmul_eq_mul]
  linarith

/-- A linear combination of interval tests equal to the occupancy
up to a constant reproduces its centered square. -/
theorem reproduce {ι κ : Type*} (I : Finset ι) (D : Finset κ)
    (w : κ → ℝ) (A : κ → ι → ℝ) (S : ι → ℝ) (s c : ℝ)
    (hs : ∑ i ∈ I, S i = I.card*s)
    (hid : ∀ i ∈ I, ∑ d ∈ D, w d*A d i = S i + c) :
    (∑ d ∈ D, w d*∑ i ∈ I, A d i*(S i-s)) = ∑ i ∈ I, (S i-s)^2 := by
  simp only [mul_sum]
  rw [sum_comm]
  have he := center I S S (-c) s hs
  simp only [sub_neg_eq_add] at he
  calc
    _ = ∑ i ∈ I, (S i+c)*(S i-s) := by
      refine sum_congr rfl fun i hi => ?_
      simp only [← mul_assoc, ← sum_mul, hid i hi]
    _ = _ := by rw [he, ← center I S S s s hs]; simp only [sq]

/-- Summing all translations inside a fibre makes the two entries independent.
Summing this identity over the nonzero fibres gives the shift decomposition. -/
theorem shifts {G : Type*} [AddGroup G] [Fintype G] (x y : G → ℝ) :
    (∑ h, ∑ g, x g*y (h+g)) = (∑ g, x g)*(∑ g, y g) := by
  rw [sum_comm, sum_mul]
  refine sum_congr rfl fun g _ => ?_
  rw [← mul_sum]
  exact congrArg (x g * ·) (Equiv.sum_comp (Equiv.addRight g) y)

/-- The integer norm of a representative of a nontrivial cube root
is positive and at most three times the squared height. -/
theorem cube_norm (u v H : ℤ) (hv : 0 < v) (hu : u^2 ≤ H^2) (hw : v^2 ≤ H^2) :
    0 < u^2+u*v+v^2 ∧ u^2+u*v+v^2 ≤ 3*H^2 := by
  constructor
  · nlinarith [sq_nonneg (2*u+v)]
  · nlinarith [sq_nonneg (u-v)]

/-- On the top square, each outside-kernel pair of height above K lands in
a coset of occupancy at least one. The exceptional pairs cost one each. -/
theorem interval_floor {ι : Type*} (I : Finset ι) (s loss : ι → ℝ) (b : ℝ)
    (h : ∀ i ∈ I, 1 ≤ s i + loss i) :
    I.card*(1-b) - (∑ i ∈ I, loss i) ≤ ∑ i ∈ I, (s i-b) := by
  have he := sum_le_sum h
  simp only [sum_const, nsmul_eq_mul, mul_one, sum_add_distrib] at he
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
  linarith

/-- The exponents in the fourth moment, the sparse cutoff and the order means. -/
theorem exponents :
    (8:ℚ)+8-2 = 14 ∧
    (1:ℚ)/2+2*(3/4) = 2 ∧
    (-8:ℚ)+2/3*(17/6)+12/3 = -19/9 ∧
    (-8:ℚ)+2/3*(17/6)+14/3 = -13/9 ∧
    (4:ℚ)-19/9 = 17/9 ∧
    (4:ℚ)*2/3-13/9 = 11/9 ∧
    -(13:ℚ)/9+2/3*(19/9) = -1/27 ∧
    -(16:ℚ)/9+11/12*(64/33) = 0 := by norm_num

end BitstringSieve.Mixed.PrimeCosets
