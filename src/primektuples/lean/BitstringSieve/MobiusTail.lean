import BitstringSieve.JointCounts

/-!
Finite steps of MOBIUS_TAIL.md. The analytic estimates and the prime
distribution input are outside Lean.
-/

open Finset
namespace BitstringSieve.MobiusTail
noncomputable section

/-- A nonempty set of marked primes contributes a zero Euler factor. -/
theorem marked_zero {ι : Type*} (I : Finset ι) (h : I.Nonempty) :
    ∏ _i ∈ I, ((1 : ℝ) - 1) = 0 := by
  obtain ⟨i, hi⟩ := h
  exact prod_eq_zero hi (sub_self _)

/-- The extra zero kills the first derivative as well. -/
theorem double_zero {a b : ℝ} (ha : a = 0) (hb : b = 0) (da db : ℝ) :
    da * b + a * db = 0 := by simp [ha, hb]

/-- Expanding any second supported weight leaves only its unit term
if the marked moments vanish. -/
theorem add_marks {ι κ : Type*} (I : Finset ι) (J : Finset κ)
    (w : ι → ℝ) (c : κ → ℝ) (e : ι → κ → ℝ) :
    ∑ i ∈ I, w i * (1 + ∑ j ∈ J, c j * e i j) - ∑ i ∈ I, w i =
      ∑ j ∈ J, c j * ∑ i ∈ I, w i * e i j := by
  simp_rw [mul_add, mul_one, mul_sum]
  rw [sum_add_distrib, add_sub_cancel_left, sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring

/-- Composite correlation after taking out the prime starts. -/
theorem remove_primes {ι : Type*} (I : Finset ι) (P : ι → Prop)
    [DecidablePred P] (u v : ι → ℝ)
    (hu : ∀ i ∈ I, P i → u i = 1) (hv : ∀ i ∈ I, P i → v i = 1) :
    ∑ i ∈ I, u i * v i = ((I.filter P).card : ℝ) +
      ∑ i ∈ I with ¬ P i, u i * v i := by
  rw [← sum_filter_add_sum_filter_not I P (fun i => u i * v i)]
  congr 1
  calc
    _ = ∑ _i ∈ I.filter P, (1 : ℝ) := by
      apply sum_congr rfl
      intro i hi
      obtain ⟨hi, hp⟩ := mem_filter.mp hi
      rw [hu i hi hp, hv i hi hp, mul_one]
    _ = _ := by simp

/-- Split the divisor list at two ordered cutoffs. -/
theorem band_change {ι : Type*} (I : Finset ι) (x : ι → ℝ)
    (w : ι → ℝ) {a b : ℝ} (h : a ≤ b) :
    (∑ i ∈ I with x i ≤ b, w i) - (∑ i ∈ I with x i ≤ a, w i) =
      ∑ i ∈ I with a < x i ∧ x i ≤ b, w i := by
  simp_rw [sum_filter]
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  by_cases ha : x i ≤ a
  · simp [ha, ha.trans h, not_lt.mpr ha]
  · simp [ha, lt_of_not_ge ha]

theorem band_bound {ι : Type*} (I : Finset ι) (w : ι → ℝ)
    (h : ∀ i ∈ I, |w i| ≤ 1) : |∑ i ∈ I, w i| ≤ (I.card : ℝ) := by
  calc
    _ ≤ ∑ i ∈ I, |w i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ I, (1 : ℝ) := sum_le_sum h
    _ = _ := by simp

theorem crossing_cost {a b k : ℝ} (h : |a-b| ≤ k) :
    max 0 (-(a*b)) ≤ k^2 / 4 := by
  have hh : (a-b)^2 ≤ k^2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg (a-b)) h 2
  exact max_le (by positivity) (by nlinarith [sq_nonneg (a+b)])

theorem integer_crossing {x y : ℤ} (h : x*y < 0) : 2 ≤ |x-y| := by
  rcases mul_neg_iff.mp h with h | h <;> rw [le_abs] <;> omega

/-- A negative product of integer cutoffs needs two jumps of the same sign. -/
theorem two_jumps {x y p q : ℤ} (h : x*y < 0) (hd : x-y = p-q)
    (hp : 0 ≤ p) (hq : 0 ≤ q) : 2 ≤ p ∨ 2 ≤ q := by
  have H := integer_crossing h
  rw [le_abs] at H
  omega

/-- Two distinct divisors of a narrow band give a rational approximation
to one after removing their common factor. -/
theorem close_pair {g u v D Y : ℝ} (hg : 0 < g)
    (hu : g*u ≤ D) (hv : D < Y*(g*v)) : u < Y*v := by
  apply lt_of_mul_lt_mul_left _ hg.le
  nlinarith only [hu, hv]

theorem band_square {ι : Type*} (I : Finset ι) (w : ι → ℝ) :
    (∑ i ∈ I, w i)^2 = ∑ i ∈ I, ∑ j ∈ I, w i * w j := by
  simp_rw [sq, sum_mul, mul_sum]

/-- The two logarithmic losses after splitting by gcd, with the
exponential tilt paid in each case. -/
theorem sparse_exponents {l : ℝ} (hl : l ≤ 1688/1000) :
    -1 + 2*(185/1000:ℝ) + (1+2*185/1000)/500 + 37/100*l < -2/1000 ∧
    -2 + 4*(185/1000:ℝ) + 2/500 + 37/100*l < -2/1000 := by
  constructor <;> linarith

/-- Absolute-error transfer with all high-count terms still signed. -/
theorem retain_signed {s u v w δ : ℝ} (h : s = u+v+w) (hu : u ≤ 0)
    (hv : v ≤ δ) : s ≤ w+δ := by linarith

/-- Piecewise linear weight obtained by joining two truncated logs. -/
def ramp (x : ℝ) : ℝ := 20*max 0 (6/25-x) - 19*max 0 (1/5-x)

theorem ramp_start {x : ℝ} (hx : x ≤ 1/5) : ramp x = 1-x := by
  unfold ramp
  rw [max_eq_right (by linarith : 0 ≤ 6/25-x),
    max_eq_right (by linarith : 0 ≤ 1/5-x)]
  ring

theorem ramp_stop {x : ℝ} (hx : 6/25 ≤ x) : ramp x = 0 := by
  unfold ramp
  rw [max_eq_left (by linarith : 6/25-x ≤ 0),
    max_eq_left (by linarith : 1/5-x ≤ 0)]
  ring

theorem ramp_slope_cost :
    (1:ℝ)/5 + 20^2*(6/25-1/5) = 81/5 := by norm_num

theorem ramp_energy :
    (20:ℝ)^2*(6/25) - 2*20*19*(1/5) + 19^2*(1/5) = 81/5 := by norm_num

theorem ramp_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ ramp x ∧ ramp x ≤ 1 := by
  unfold ramp
  cases le_total x (1/5) with
  | inl h =>
    rw [max_eq_right (by linarith : 0 ≤ 6/25-x),
      max_eq_right (by linarith : 0 ≤ 1/5-x)]
    constructor <;> linarith
  | inr h =>
    rw [max_eq_left (by linarith : 1/5-x ≤ 0)]
    rcases le_total x (6/25) with hx | hx
    · rw [max_eq_right (by linarith : 0 ≤ 6/25-x)]
      constructor <;> linarith
    · rw [max_eq_left (by linarith : 6/25-x ≤ 0)]
      constructor <;> linarith

theorem two_small {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x+y ≤ 1/5) : 1-ramp x-ramp y+ramp (x+y) = 0 := by
  rw [ramp_start (by linarith : x ≤ 1/5), ramp_start (by linarith : y ≤ 1/5),
      ramp_start h]
  ring

theorem band_error {u i : ℝ} (hu : i ≤ u) (hi : i = 0 ∨ i = 1) :
    (u-i)^2 ≤ u^2-i := by
  rcases hi with h | h <;> subst i <;> nlinarith

theorem rough_transfer {a b c δ : ℝ} (h : |a-b| ≤ δ)
    (hb : b ≤ c-δ) : a ≤ c := by linarith [(abs_le.mp h).2]

end
end BitstringSieve.MobiusTail
