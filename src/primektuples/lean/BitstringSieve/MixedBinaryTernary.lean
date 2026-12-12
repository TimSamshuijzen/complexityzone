import BitstringSieve.MixedFixedPower

/-!
The binary-ternary digit interaction. These are the finite identities
used in BINARY_TERNARY.md. No distribution estimate is assumed in them.
-/
open Finset
namespace BitstringSieve.Mixed.BinaryTernary
noncomputable section

/-- Twice the square of a ternary Fourier coefficient. -/
def spread (x y z : ℝ) : ℝ := (x-y)^2 + (y-z)^2 + (z-x)^2

theorem spread_nonneg (x y z : ℝ) : 0 ≤ spread x y z := by
  unfold spread
  positivity

theorem spread_zero (x y z : ℝ) : spread x y z = 0 ↔ x = y ∧ y = z := by
  unfold spread
  constructor
  · intro h
    have ha : (x-y)^2 = 0 := by nlinarith [sq_nonneg (x-y), sq_nonneg (y-z), sq_nonneg (z-x)]
    have hb : (y-z)^2 = 0 := by nlinarith [sq_nonneg (x-y), sq_nonneg (y-z), sq_nonneg (z-x)]
    exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp ha), sub_eq_zero.mp (sq_eq_zero_iff.mp hb)⟩
  · rintro ⟨rfl, rfl⟩
    simp

theorem spread_energy (x y z : ℝ) :
    spread x y z = 3*(x^2+y^2+z^2)-(x+y+z)^2 := by unfold spread; ring

/-- The two rows a,b,c and d,e,f are indexed by the binary digit.
The columns are indexed by the ternary digit. -/
theorem six_cells (a b c d e f : ℝ) :
    6*(a^2+b^2+c^2+d^2+e^2+f^2) -
    2*((a+b+c)^2+(d+e+f)^2) -
    3*((a+d)^2+(b+e)^2+(c+f)^2) + (a+b+c+d+e+f)^2 =
      spread (a-d) (b-e) (c-f) := by
  unfold spread
  ring

/-- Orthogonal decomposition after the parent mean is removed. -/
theorem three_parts (a b c d e f : ℝ) :
    6*(a^2+b^2+c^2+d^2+e^2+f^2) - (a+b+c+d+e+f)^2 =
      (a+b+c-d-e-f)^2 + spread (a+d) (b+e) (c+f) +
      spread (a-d) (b-e) (c-f) := by
  unfold spread
  ring

/-- Equal margins do not exclude an interaction. -/
theorem hidden (c : ℝ) :
    spread (1+c + (1-c)) (1-c + (1+c)) (1+1) = 0 ∧
    ((1+c)+(1-c)+1-((1-c)+(1+c)+1))^2 = 0 ∧
    spread (1+c - (1-c)) (1-c - (1+c)) (1-1) = 24*c^2 := by
  unfold spread
  constructor
  · ring
  constructor <;> ring

/-- Any 2 by 3 table can be changed by row and column effects
without changing the interaction. -/
theorem add_margins (a b c d e f u v x y z : ℝ) :
    spread ((a+u+x)-(d+v+x)) ((b+u+y)-(e+v+y)) ((c+u+z)-(f+v+z)) =
      spread (a-d) (b-e) (c-f) := by unfold spread; ring

/-- A constant minus the observed imbalance has the same energy. -/
theorem complement (x y z c : ℝ) :
    spread (c-x) (c-y) (c-z) = spread x y z := by unfold spread; ring

/-- Complementing on both axes keeps the sign of a linear contrast. -/
theorem both_composite (pp pc cp cc : ℝ) :
    cc - pp = (pp+pc+cp+cc) - (pp+pc) - (pp+cp) := by ring

/-- The mixed difference of the variance over a grid of digit depths. -/
def delta (V : ℕ → ℕ → ℝ) (i j : ℕ) :=
  V (i+1) (j+1) - V (i+1) j - V i (j+1) + V i j

theorem depth_grid (V : ℕ → ℕ → ℝ) (m n : ℕ) :
    (∑ i ∈ range m, ∑ j ∈ range n, delta V i j) =
      V m n - V m 0 - V 0 n + V 0 0 := by
  have row (i : ℕ) : (∑ j ∈ range n, delta V i j) =
      (V (i+1) n - V (i+1) 0) - (V i n - V i 0) := by
    have h (j : ℕ) : delta V i j = (V (i+1) (j+1) - V (i+1) j) -
        (V i (j+1) - V i j) := by unfold delta; ring
    simp_rw [h]
    rw [sum_sub_distrib, sum_range_sub (V (i+1)), sum_range_sub (V i)]
  simp_rw [row]
  rw [sum_range_sub (fun i => V i n - V i 0)]
  ring

theorem depth_bound (V : ℕ → ℕ → ℝ) (m n : ℕ)
    (h : V 0 0 ≤ V m 0) (h0 : 0 ≤ V 0 n) :
    (∑ i ∈ range m, ∑ j ∈ range n, delta V i j) ≤ V m n := by
  rw [depth_grid]
  linarith

/-- Projected ordered pairs at multiples of 1, 2, 3 and 6.
The normalizations give a common coefficient on self-pairs. -/
def binary (s t : ℝ) := 2*t-s
def ternary (s u : ℝ) := (3*u-s)/2
def joint (s t u v : ℝ) := (6*v-3*u-2*t+s)/2

theorem diagonal (s t u v d : ℝ) :
    binary (s+d) (t+d) = binary s t + d ∧
    ternary (s+d) (u+d) = ternary s u + d ∧
    joint (s+d) (t+d) (u+d) (v+d) = joint s t u v + d := by
  unfold binary ternary joint
  constructor
  · ring
  constructor <;> ring

theorem bulk (x : ℝ) :
    binary x (x/2) = 0 ∧ ternary x (x/3) = 0 ∧
    joint x (x/2) (x/3) (x/6) = 0 := by
  unfold binary ternary joint
  constructor
  · ring
  constructor <;> ring

/-- Removing the common leading contribution leaves a second difference. -/
def compareDigits (b c s t u v : ℝ) :=
  (joint s t u v - binary s t)/(3*c/2) -
  (joint s t u v - ternary s u)/(2*b)

def poly (A B C x : ℝ) := A*x^2+B*x+C

theorem quadratic (A B C x b c : ℝ) (hb : b ≠ 0) (hc : c ≠ 0) :
    compareDigits b c (poly A B C x) (poly A B C (x-b))
      (poly A B C (x-c)) (poly A B C (x-b-c)) = A*(3*b-2*c) := by
  unfold compareDigits joint binary ternary poly
  field_simp
  ring

theorem log_ratio : 2*Real.log 3 - 3*Real.log 2 = Real.log (9/8) := by
  rw [show (9:ℝ)/8 = 3^2/2^3 by norm_num, Real.log_div (by norm_num) (by norm_num),
    Real.log_pow, Real.log_pow]
  norm_num

theorem curvature (S B C x : ℝ) :
    compareDigits (Real.log 2) (Real.log 3)
      (poly (-1/(2*S)) B C x) (poly (-1/(2*S)) B C (x-Real.log 2))
      (poly (-1/(2*S)) B C (x-Real.log 3))
      (poly (-1/(2*S)) B C (x-Real.log 2-Real.log 3)) =
      Real.log (9/8) / (2*S) := by
  rw [quadratic _ _ _ _ _ _ (Real.log_pos (by norm_num)).ne'
    (Real.log_pos (by norm_num)).ne', ← log_ratio]
  ring

end
end BitstringSieve.Mixed.BinaryTernary
