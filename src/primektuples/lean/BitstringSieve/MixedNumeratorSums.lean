import BitstringSieve.MixedCubicRotations

/-!
Finite steps for NUMERATOR_SUMS.md. The divisor estimate, the choice of
Fourier majorant and the analytic anchor estimates are outside Lean.
-/
open Finset
namespace BitstringSieve.Mixed.NumeratorSums

/-- Count a nonnegative Fourier weight by the multiplicity of the product
frequency. The zero frequency can be handled separately. -/
theorem frequency {ι κ : Type*} [DecidableEq κ] (I : Finset ι) (G : Finset κ)
    (f : ι → κ) (w : κ → ℝ) (M : ℝ)
    (hf : ∀ i ∈ I, f i ∈ G) (hw : ∀ k ∈ G, 0 ≤ w k)
    (hm : ∀ k ∈ G, ((I.filter fun i => f i = k).card : ℝ) ≤ M) :
    (∑ i ∈ I, w (f i)) ≤ M * ∑ k ∈ G, w k := by
  rw [← sum_fiberwise_of_maps_to hf, mul_sum]
  refine sum_le_sum fun k hk => ?_
  calc
    _ = ∑ _i ∈ I.filter (fun i => f i = k), w k :=
      sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hm k hk) (hw k hk)

/-- Difference pairs transform to a square when conjugate factors are used. -/
theorem difference {ι : Type*} (I : Finset ι) (a : ι → ℂ) :
    (∑ i ∈ I, ∑ j ∈ I, a i * star (a j)) =
      (∑ i ∈ I, a i) * star (∑ j ∈ I, a j) := by
  rw [star_sum, sum_mul_sum]

/-- At fixed denominator the square splits into its diagonal and the
ordered unequal-numerator pairs, without an absolute value. -/
theorem split {ι : Type*} [DecidableEq ι] (I : Finset ι) (a : ι → ℝ) :
    (∑ i ∈ I, a i)^2 = (∑ i ∈ I, a i^2) +
      ∑ i ∈ I, ∑ j ∈ I.erase i, a i * a j := by
  rw [sq, sum_mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i hi => by rw [← add_sum_erase I _ hi, sq]

/-- Extending a tree by one leaf costs at most the largest neighborhood mass. -/
theorem leaf {ι κ : Type*} (I : Finset ι) (J : Finset κ) (w : ι → ℝ)
    (edge : ι → κ → ℝ) (D : ℝ) (hw : ∀ i ∈ I, 0 ≤ w i)
    (hd : ∀ i ∈ I, ∑ j ∈ J, edge i j ≤ D) :
    (∑ i ∈ I, ∑ j ∈ J, w i * edge i j) ≤ (∑ i ∈ I, w i) * D := by
  rw [sum_mul]
  exact sum_le_sum fun i hi => by
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hd i hi) (hw i hi)

/-- Connected three-vertex polynomial on the three edge indicators. -/
def triple (a b c : ℝ) := a*b+a*c+b*c-a*b*c

/-- Connected four-vertex polynomial in the order 12,13,14,23,24,34.
Group by the component containing the first vertex. -/
def fourth (a b c d e f : ℝ) :=
  (1-a)*(1-b)*(1-c)*(1-d)*(1-e)*(1-f) - (1-d)*(1-e)*(1-f) +
  a*(1-f) + b*(1-e) + c*(1-d) - triple a b d - triple a c e - triple b c f

theorem three (a b c : ℝ) :
    (1-a)*(1-b)*(1-c) = 1 - (a+b+c) + triple a b c := by
  unfold triple
  ring

theorem four (a b c d e f : ℝ) :
    (1-a)*(1-b)*(1-c)*(1-d)*(1-e)*(1-f) =
    1 - (a+b+c+d+e+f) + (a*f+b*e+c*d) +
    (triple a b d + triple a c e + triple b c f + triple d e f) +
    fourth a b c d e f := by
  unfold fourth triple
  ring

/-- Eliminate the two-vertex term without a smallness hypothesis on it. -/
theorem remove_pairs (S B T Q : ℝ) :
    3*(S^2-B)^2 - (S^4-6*B*S^2+3*B^2+4*T*S+Q) =
      2*S^4-4*T*S-Q := by ring

/-- A lower bound for the disjoint fourfold sum suffices. -/
theorem one_sided {S D F T Q R : ℝ}
    (hi : 3*D^2-F = 2*S^4-4*T*S-Q) (hf : 3*D^2-R ≤ F) :
    2*S^4 ≤ R + 4 * |T| * |S| + |Q| := by
  have h : T*S ≤ |T| * |S| := by rw [← abs_mul]; exact le_abs_self _
  linarith [le_abs_self Q]

/-- Symmetric subsampling of both integer coordinates with the same signs.
Divide by four to obtain the retained mass for signs in {-1,1}. -/
theorem subsample {ι : Type*} (I : Finset ι) (a : ι → ι → ℝ) (e : ι → ℝ)
    (hs : ∀ i j, a i j = a j i) :
    (∑ i ∈ I, ∑ j ∈ I, a i j * ((1+e i)*(1+e j))) =
    (∑ i ∈ I, ∑ j ∈ I, a i j) + 2 * (∑ i ∈ I, e i * ∑ j ∈ I, a i j) +
    ∑ i ∈ I, ∑ j ∈ I, a i j * e i * e j := by
  have h : (∑ i ∈ I, ∑ j ∈ I, a i j * e j) =
      ∑ i ∈ I, e i * ∑ j ∈ I, a i j := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by rw [hs j i, mul_comm]
  have k : (∑ i ∈ I, ∑ j ∈ I, a i j * e i) =
      ∑ i ∈ I, e i * ∑ j ∈ I, a i j := by
    exact sum_congr rfl fun i _ => by rw [← sum_mul, mul_comm]
  simp only [mul_add, add_mul, one_mul, mul_one, sum_add_distrib, h, k]
  ring

/-- After sign orthogonality the two surviving types of terms are the
linear square and the two orientations of a repeated pair. -/
theorem subsample_variance (L P : ℝ) :
    (L+P)/4 + 2*L/16 = P/4 + 3*L/8 := by ring

theorem exponents :
    (-8:ℚ) + 4 + 41/12 = -7/12 ∧
    (-7:ℚ)/12 + 23/40 = -1/120 ∧
    (4:ℚ)/5 - 7/12 = 13/60 ∧
    (4:ℚ)/5 - 2*7/12 = -11/30 ∧
    (4:ℚ)/5 - 3*7/12 = -19/20 ∧
    (4:ℚ)/5 + 2*(1/6-7/12) = -1/30 ∧
    (4:ℚ)/5 + 3*(1/6-7/12) = -9/20 ∧
    (1:ℚ)/120 > 1/130 := by norm_num

end BitstringSieve.Mixed.NumeratorSums
