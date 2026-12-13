import BitstringSieve.MixedDistinctRectangles

/-!
Finite algebra for RECIPROCAL_SECTIONS.md. The geometric dimension
estimates, cohomology and analytic passage to prime counts are outside Lean.
-/
open Finset
namespace BitstringSieve.Mixed.ReciprocalSections

/-- Summing the nonzero scalar multiples of each projective point.
The inner character sum is supplied by orthogonality. -/
theorem orbit_total {α : Type*} (s : Finset α) (P : α → Prop) [DecidablePred P]
    (p : ℤ) :
    (∑ i ∈ s, if P i then p-1 else -1) = p * (s.filter P).card - (s.card : ℤ) := by
  have he (i : α) : (if P i then p-1 else -1) = (if P i then p else 0) - 1 := by
    split <;> ring
  simp only [he, sum_sub_distrib, ← sum_filter, sum_const, nsmul_eq_mul]
  ring

/-- The extra Tate class in degree two and the rational exceptional quadrics. -/
theorem node_correction (p n : ℤ) :
    p^4*n - p*((1+p+p^2+p^3)*n-n) = -(p^3+p^2)*n := by ring

/-- The critical point equations on the chart with first multiplier one. -/
theorem critical_chart {F : Type*} [Field F] {ι : Type*} (s : Finset ι)
    (a b r : ι → F) (t : F) (hr : ∀ i ∈ s, r i ≠ 0)
    (hs : ∀ i ∈ s, r i ^ 2 = a i + t * b i) :
    ((∑ i ∈ s, a i / r i) = 0 ∧ (∑ i ∈ s, b i / r i) = 0) ↔
    ((∑ i ∈ s, r i) = 0 ∧ (∑ i ∈ s, b i / r i) = 0) := by
  have he : (∑ i ∈ s, r i) = (∑ i ∈ s, a i / r i) + t * (∑ i ∈ s, b i / r i) := by
    rw [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    rw [← mul_div_assoc, ← add_div, ← hs i hi, sq, mul_div_cancel_right₀ _ (hr i hi)]
  constructor
  · rintro ⟨ha,hb⟩
    exact ⟨by rw [he, ha, hb, mul_zero, add_zero], hb⟩
  · rintro ⟨hf,hb⟩
    rw [he, hb, mul_zero, add_zero] at hf
    exact ⟨hf,hb⟩

/-- If the lower right entry is nonzero, the kernel of the symmetric
matrix is exactly the radial line. Otherwise the matrix is zero. -/
theorem radial_kernel {F : Type*} [Field F] (a b c t : F)
    (ha : a+b*t = 0) (hb : b+c*t = 0) :
    (c = 0 → a = 0 ∧ b = 0) ∧ (c ≠ 0 → ∀ u v : F,
      (a*u+b*v = 0 ∧ b*u+c*v = 0) ↔ v = t*u) := by
  constructor
  · intro hc
    rw [hc, zero_mul, add_zero] at hb
    rw [hb, zero_mul, add_zero] at ha
    exact ⟨ha,hb⟩
  · intro hc u v
    constructor
    · rintro ⟨_,h⟩
      apply mul_left_cancel₀ hc
      linear_combination h - u * hb
    · rintro rfl
      constructor
      · linear_combination u * ha
      · linear_combination u * hb

/-- A block of signed roots cannot have both sums zero.
The cubic symmetric sum is the reciprocal sum times the product. -/
theorem block_obstruction {F : Type*} [Field F] (a b c d : F)
    (h2 : (2 : F) ≠ 0) (hr : a^2 ≠ b^2) (hc : a^2 ≠ c^2)
    (hs : a^2+d^2 = b^2+c^2) (he : a*b*c+a*b*d+a*c*d+b*c*d = 0) :
    a+b+c+d ≠ 0 := by
  intro h
  have hp : (a+b)*(a+c)*(a+d) = 0 := by linear_combination a^2 * h + he
  rcases mul_eq_zero.mp hp with h0 | h0
  · rcases mul_eq_zero.mp h0 with hb | ha
    · apply hr
      linear_combination (a-b) * hb
    · apply hc
      linear_combination (a-c) * ha
  · have hbc : b+c = 0 := by linear_combination h - h0
    apply hr
    apply mul_left_cancel₀ h2
    linear_combination hs + (a-d)*h0 - (b-c)*hbc

/-- Along the shift that fixes the four radicands only the derivative moves. -/
theorem translate_block {F : Type*} [Field F] (a b t h : F) :
    a+t*h + t*(b-h) = a+t*b := by ring

/-- At the axis, opposite signs in both rows give a difference of squares. -/
theorem axis_second {F : Type*} [Field F] (b d u v : F) :
    b^2*u^3 + d^2*(-u)^3 + b^2*v^3 + d^2*(-v)^3 =
      (b-d)*(b+d)*(u^3+v^3) := by ring

/-- No capped origin, one capped origin alone, two capped positions
including an origin, three capped positions, or at least four. -/
theorem squarefree_budget (n g b e m d z : ℝ)
    (hn : 0 ≤ n) (hg : 0 ≤ g) (hb : 0 ≤ b) (he : 0 ≤ e)
    (hm : 0 ≤ m) (hd : 0 ≤ d) (hu : d ≤ 2)
    (hz : 2*d+e+g+b+2*m ≤ z ∨
          1+2*d+e+g+3*m+max 0 (b-2) ≤ z ∨
          2+d+2*m ≤ z ∨ 3+m ≤ z ∨ 4 ≤ z) :
    min 4 (n+g+b+e+m+d) ≤ n+(g+b+e)/2+z := by
  have h4 := min_le_left (4:ℝ) (n+g+b+e+m+d)
  have ht := min_le_right (4:ℝ) (n+g+b+e+m+d)
  rcases hz with h | h | h | h | h
  · linarith
  · linarith [le_max_left (0:ℝ) (b-2), le_max_right (0:ℝ) (b-2)]
  · linarith
  · linarith
  · linarith

theorem selected_cost :
    ((2:ℝ)-4)/2 = -1 ∧ ((2:ℝ)-4)/8 = -1/4 := by norm_num

/-- The costs from the earlier inverse-sum argument at γ = 1. -/
noncomputable def loss (h r a k : ℝ) : ℝ :=
  16*k+4*(a+r)-8*h + max 0 (r-3*a) - min (a+r-h) (r-a) + max 0 (r-a-4*k)

open BitstringSieve.Mixed.DistinctRectangles

theorem row (h r a k t : ℝ) (ht : h+r = 1+t) (hu : t < 8/81)
    (hs : 4*r ≤ 3*h+6*t) (he : a ≤ h-r+2*t)
    (ha : r-t-h/2 ≤ a) (hk : k ≤ t) :
    loss h r a k < 0 ∧ repeated h r a k < 0 := by
  unfold loss repeated
  simp only [max_def, min_def]
  split_ifs <;> constructor <;> linarith

theorem comparable (b a k : ℝ) (hu : b < 11/20)
    (he : a ≤ 2*(2*b-1)) (hc : b-4*k ≤ a) (hk : k ≤ 2*b-1) :
    loss b b a k < 0 ∧ repeated b b a k < 0 := by
  unfold loss repeated
  simp only [max_def, min_def]
  split_ifs <;> constructor <;> linarith

theorem separate (h r a k t : ℝ) (ht : h+r = 1+t) (hu : t < 2/29)
    (hs : 4*r ≤ 3*h+6*t) (he : a ≤ t+h/2)
    (hc : 2*h-r-4*k ≤ a) (hk : k ≤ t) :
    loss h r a k < 0 ∧ repeated h r a k < 0 := by
  unfold loss repeated
  simp only [max_def, min_def]
  split_ifs <;> constructor <;> linarith

theorem separate_free (h r t : ℝ) (hr : 1/2 ≤ r) (ht : h+r = 1+t)
    (hu : t < 2/29) (hs : 4*r ≤ 3*h+6*t) :
    2*r/3 ≤ t+h/2 ∧ t+h/2 < 3*r/4 := by constructor <;> linarith

theorem separate_long (h r t a : ℝ) (ht : h+r = 1+t)
    (hu : t < 2/29) (hs : 3*h+6*t < 4*r) (ha : r/2 ≤ a) (hb : a ≤ 2*r/3) :
    (h-r+2*t-(r-a) < 0 ∧ 4*t-a < 0) ∨
    (h-r+2*t-a < 0 ∧ 4*t-r < 0 ∧ 2*t+a-r < 0 ∧
     2*t+3*a-r-h < 0 ∧ 4*t+2*a-r-h < 0) := by
  by_cases hc : 4*t < a
  · left
    constructor <;> linarith
  · right
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

end BitstringSieve.Mixed.ReciprocalSections
