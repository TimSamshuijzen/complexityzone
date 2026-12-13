import BitstringSieve.MixedReciprocalSections

/-!
Scalar translates of the selected sample. See GAP_AVERAGES.md.
The finite fourth moment argument starts from two explicit row bounds
on the overlap matrix. The number theory providing them is outside Lean.
-/
open Finset
namespace BitstringSieve.Mixed.GapAverages

/-- After centering all squared entries at one, both first-order
terms in the row and column expansions have the same mean. -/
theorem center_repetitions (s t a b c k : ℝ)
    (hs : s = 1+2*a+b) (ht : t = 1+2*a+c) :
    k*(s+t) - 2*k = k*(4*a+b+c) := by
  rw [hs, ht]
  ring

/-- Cross terms of two linearly independent affine arguments factor
after this invertible change of variables. -/
theorem recover_pair {F : Type*} [Field F] (a b c d u v : F) (hd : a*d-b*c ≠ 0) :
    ((a*u+b*v)*d-(c*u+d*v)*b)/(a*d-b*c) = u ∧
    ((c*u+d*v)*a-(a*u+b*v)*c)/(a*d-b*c) = v := by
  constructor <;> apply (div_eq_iff hd).mpr <;> ring

/-- The selected slope determines the determinant condition. -/
theorem same_direction {F : Type*} [Field F] (s t d e x y : F)
    (hs : s ≠ 0) (ht : t ≠ 0) (h : (s*e)*(-t*x) = (-s*d)*(t*y)) :
    e*x = d*y := by
  apply mul_left_cancel₀ (mul_ne_zero hs ht)
  linear_combination -h

/-- For a fixed slope, two selected scalars overlap by a ratio of small integers. -/
theorem scalar_overlap {F : Type*} [Field F] (a h g j k : F)
    (ha : a ≠ 0) (hg : g ≠ 0) (hj : j ≠ 0) :
    a*(h*j) = a*(g*k) ↔ h/g = k/j := by
  rw [mul_right_inj' ha, div_eq_div_iff hg hj, mul_comm k g]

/-- At most one reduced fraction of small height can represent a
given residue while the cross products are smaller than the modulus. -/
theorem small_ratio (x y u v p : ℤ) (hx : 0 < x*v) (hu : 0 < y*u)
    (ha : x*v ≤ p) (hb : y*u ≤ p) (hd : p ∣ x*v-y*u) : x*v = y*u := by
  have hp : 0 < p := by omega
  by_contra he
  have h := Int.le_of_dvd (show 0 < |x*v-y*u| from abs_pos.mpr (sub_ne_zero.mpr he))
      (show p ∣ |x*v-y*u| by exact (dvd_abs _ _).mpr hd)
  rw [le_abs] at h
  omega

/-- Cubic form of Young's inequality without fractional powers. -/
theorem cubic_young (x y : ℝ) :
    4*x^3*y ≤ 3*x^4+y^4 := by
  have h : 0 ≤ (x-y)^2*((x+y)^2+2*x^2) := by positivity
  linarith only [show 0 ≤ 3*x^4+y^4-4*x^3*y by
    convert h using 1
    ring]

/-- A row of the Gram matrix, restricted to smaller coefficients.
The two premises correspond to ratios of height at most 1/x² and
to the complementary fourth-power tail. -/
theorem cubic_row {ι : Type*} (I : Finset ι) (a c : ι → ℝ)
    (x D : ℝ) (hx : 0 < x) (hD : 1 ≤ D)
    (ha : ∀ i ∈ I, 0 ≤ a i) (hc : ∀ i ∈ I, 0 ≤ c i)
    (h4 : ∑ i ∈ I, a i^4 ≤ 1) (near : ι → Prop) [DecidablePred near]
    (hs : (∑ i ∈ I with near i, c i)*x^2 ≤ D)
    (hl : (∑ i ∈ I with ¬ near i, c i^4) ≤ D*x^4) :
    (∑ i ∈ I, if a i ≤ x then a i^3*c i else 0) ≤ 2*D*x := by
  have how (i : ι) (hi : i ∈ I) :
      4*x^3*(if a i ≤ x then a i^3*c i else 0) ≤
        (if near i then 4*x^6*c i else 0) + 3*x^4*a i^4 +
          (if ¬ near i then c i^4 else 0) := by
    have hc' := hc i hi
    by_cases hn : near i
    · simp only [hn, ↓reduceIte, not_true_eq_false, add_zero]
      split
      · next h =>
          have hp := mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (ha i hi) h 3) (show 0 ≤ 4*x^3*c i by positivity)
          linarith only [hp, show 0 ≤ 3*x^4*a i^4 by positivity]
      · simp only [mul_zero]
        positivity
    · simp only [hn, ↓reduceIte, not_false_eq_true, zero_add]
      split
      · linarith only [cubic_young (x*a i) (c i)]
      · simp only [mul_zero]
        positivity
  have H := sum_le_sum how
  simp only [sum_add_distrib, ← sum_filter, ← mul_sum] at H
  rw [← sum_filter]
  apply le_of_mul_le_mul_left _ (show 0 < 4*x^3 by positivity)
  linarith only [H, hl, mul_le_mul_of_nonneg_right hs (show 0 ≤ 4*x^4 by positivity),
    mul_le_mul_of_nonneg_left h4 (show 0 ≤ 3*x^4 by positivity),
    mul_le_mul_of_nonneg_right hD (show 0 ≤ x^4 by positivity)]

/-- Orient each off-diagonal pair toward its larger coefficient. -/
theorem gram_fourth {ι : Type*} (I : Finset ι) (a : ι → ℝ)
    (C : ι → ι → ℝ) (D : ℝ) (hD : 1 ≤ D)
    (ha : ∀ i ∈ I, 0 ≤ a i) (h4 : ∑ i ∈ I, a i^4 ≤ 1)
    (hc : ∀ i ∈ I, ∀ j ∈ I, 0 ≤ C i j)
    (hs : ∀ i ∈ I, ∀ j ∈ I, C i j = C j i)
    (hrow : ∀ i ∈ I, 0 < a i →
      (∑ j ∈ I, if a j ≤ a i then a j^3*C i j else 0) ≤ 2*D*a i) :
    (∑ i ∈ I, ∑ j ∈ I, a i^3*a j^3*C i j) ≤ 4*D := by
  let f (i j : ι) := a i^3 * (if a j ≤ a i then a j^3*C i j else 0)
  have one : (∑ i ∈ I, ∑ j ∈ I, f i j) ≤ 2*D := by
    calc
      _ ≤ ∑ i ∈ I, 2*D*a i^4 := by
        apply sum_le_sum
        intro i hi
        unfold f
        rw [← mul_sum]
        rcases (ha i hi).eq_or_lt with he | he
        · simp [← he]
        · exact (mul_le_mul_of_nonneg_left (hrow i hi he)
            (pow_nonneg (ha i hi) 3)).trans_eq (by ring)
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_of_le_one_right (by linarith) h4
  calc
    _ ≤ ∑ i ∈ I, ∑ j ∈ I, (f i j + f j i) := by
      refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
      unfold f
      rw [hs j hj i hi]
      have hp := ha i hi
      have hq := ha j hj
      have hr := hc i hi j hj
      have hn : 0 ≤ a i^3*a j^3*C i j := by positivity
      split_ifs <;> ring_nf <;> linarith
    _ ≤ _ := by
      simp only [sum_add_distrib]
      rw [sum_comm (f := fun i j => f j i)]
      linarith

/-- Duality for a rectangular incidence matrix. The input is the
bound for all nonnegative test vectors of fourth norm one. -/
theorem analysis_fourth {ι κ : Type*} (I : Finset ι) (J : Finset κ)
    (W : ι → κ → ℝ) (v : κ → ℝ) (b : ι → ℝ) (D : ℝ)
    (hb : ∀ i ∈ I, 0 ≤ b i) (he : ∀ i ∈ I, b i = ∑ t ∈ J, W i t * v t)
    (hd : ∀ a : ι → ℝ, (∀ i ∈ I, 0 ≤ a i) → (∑ i ∈ I, a i^4) = 1 →
      (∑ t ∈ J, (∑ i ∈ I, a i^3*W i t)^2) ≤ D) :
    (∑ i ∈ I, b i^4) ≤ (D * ∑ t ∈ J, v t^2)^2 := by
  let X := ∑ i ∈ I, b i^4
  let z := Real.sqrt (Real.sqrt X)
  have hx : 0 ≤ X := sum_nonneg fun _ _ => by positivity
  have hz : z^4 = X := by
    rw [show (4:ℕ) = 2*2 by decide, pow_mul]
    unfold z
    rw [Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hx]
  change X ≤ _
  rcases hx.eq_or_lt with h | h
  · rw [← h]
    exact sq_nonneg _
  have hp : 0 < z := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr h)
  let a (i : ι) := b i / z
  have hu : ∑ i ∈ I, a i^4 = 1 := by
    simp only [a, div_pow, ← sum_div, hz]
    exact div_self h.ne'
  have hv := hd a (fun i hi => div_nonneg (hb i hi) hp.le) hu
  have ht : (∑ t ∈ J, (∑ i ∈ I, a i^3*W i t)*v t) = z := by
    simp only [sum_mul]
    rw [sum_comm]
    calc
      _ = ∑ i ∈ I, a i^4*z := by
        apply sum_congr rfl
        intro i hi
        simp only [mul_assoc, ← mul_sum, ← he i hi]
        unfold a
        field_simp
        ring
      _ = z := by rw [← sum_mul, hu, one_mul]
  have hc := sum_mul_sq_le_sq_mul_sq J (fun t => ∑ i ∈ I, a i^3*W i t) v
  rw [ht] at hc
  have h2 := hc.trans (mul_le_mul_of_nonneg_right hv
    (sum_nonneg fun t _ => sq_nonneg (v t)))
  exact le_trans (le_of_eq (show X = (z^2)^2 by rw [← pow_mul]; exact hz.symm))
    (pow_le_pow_left₀ (sq_nonneg _) h2 2)

/-- The normalized overlaps of a family of samples. -/
theorem gram_identity {ι κ : Type*} (I : Finset ι) (J : Finset κ)
    (W : ι → κ → ℝ) (a : ι → ℝ) :
    (∑ t ∈ J, (∑ i ∈ I, a i^3*W i t)^2) =
      ∑ i ∈ I, ∑ j ∈ I, a i^3*a j^3*(∑ t ∈ J, W i t*W j t) := by
  simp only [sq, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun t _ => by ring

/-- Strong fourth moment for any finite sampling matrix whose normalized
overlaps obey a small-height sum bound and a fourth-power tail bound. -/
theorem sampling_bound {ι κ : Type*} (I : Finset ι) (J : Finset κ)
    (W : ι → κ → ℝ) (v : κ → ℝ) (b : ι → ℝ) (C : ι → ι → ℝ)
    (D s : ℝ) (hD : 1 ≤ D) (hs : 0 < s)
    (hb : ∀ i ∈ I, 0 ≤ b i) (he : ∀ i ∈ I, b i = ∑ t ∈ J, W i t*v t)
    (hc : ∀ i ∈ I, ∀ j ∈ I, 0 ≤ C i j)
    (hov : ∀ i ∈ I, ∀ j ∈ I, (∑ t ∈ J, W i t*W j t) = s*C i j)
    (hrow : ∀ i ∈ I, ∀ x : ℝ, 0 < x → x ≤ 1 →
      ∃ near : ι → Bool, (∑ j ∈ I with near j, C i j)*x^2 ≤ D ∧
        (∑ j ∈ I with ¬ (near j = true), (C i j)^4) ≤ D*x^4) :
    (∑ i ∈ I, b i^4) ≤ (s*(4*D) * ∑ t ∈ J, v t^2)^2 := by
  apply analysis_fourth I J W v b _ hb he
  intro a ha h4
  rw [gram_identity]
  have symm : ∀ i ∈ I, ∀ j ∈ I, C i j = C j i := by
    intro i hi j hj
    apply mul_left_cancel₀ hs.ne'
    rw [← hov i hi j hj, ← hov j hj i hi]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  calc
    _ = s * (∑ i ∈ I, ∑ j ∈ I, a i^3*a j^3*C i j) := by
      simp only [mul_sum]
      refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
      rw [← mul_sum, hov i hi j hj]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hs.le
      apply gram_fourth I a C D hD ha h4.le hc symm
      intro i hi hx
      have h1 : a i ≤ 1 := by
        have hle : a i^4 ≤ (1 : ℝ)^4 := by
          rw [one_pow, ← h4]
          exact single_le_sum (f := fun j => a j^4) (fun j _ => by positivity) hi
        exact le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) zero_le_one hle
      obtain ⟨near, hu, hl⟩ := hrow i hi (a i) hx h1
      exact cubic_row I a (C i) (a i) D hx hD ha (hc i hi) h4.le
        (fun j => near j = true) hu hl

/-- The factor 1/K in the fourth norm of the selected errors. -/
theorem scale (k : ℝ) (hk : 0 < k) :
    ((k^2 / (k^6)^2) * k^4 * k^4)^2 = 1/k^4 := by
  field_simp
  ring

end BitstringSieve.Mixed.GapAverages
