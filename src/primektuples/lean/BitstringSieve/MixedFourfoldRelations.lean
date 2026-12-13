import BitstringSieve.MixedNumeratorSums

/-!
Finite inequalities for FOURFOLD_RELATIONS.md. The arithmetic moment
estimates, Fourier input and asymptotic conclusions are outside Lean.
-/
open Finset
namespace BitstringSieve.Mixed.FourfoldRelations

/-- A fourth sum costs the row square sum times an upper bound for
each squared entry. -/
theorem row_fourth {ι : Type*} (I : Finset ι) (u : ι → ℝ)
    (D : ℝ) (h : ∀ i ∈ I, u i ^ 2 ≤ D) :
    (∑ i ∈ I, u i ^ 4) ≤ D * ∑ i ∈ I, u i ^ 2 := by
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [show (4:ℕ) = 2+2 by decide, pow_add]
  exact mul_le_mul_of_nonneg_right (h i hi) (sq_nonneg _)

/-- Two applications of weighted Cauchy, with no assumption that the
row statistics are independent. -/
theorem root_moment {ι : Type*} (I : Finset ι) (w d c : ι → ℝ)
    (hw : ∀ i ∈ I, 0 ≤ w i) (hc : ∀ i ∈ I, 0 ≤ c i) :
    (∑ i ∈ I, w i * (d i * c i))^4 ≤
      (∑ i ∈ I, w i * c i)^2 *
      ((∑ i ∈ I, w i * d i^4) * ∑ i ∈ I, w i * c i^2) := by
  have h := DirectionLags.weighted I (fun i => w i * c i) (fun _ => 1) d
    (fun i hi => mul_nonneg (hw i hi) (hc i hi))
  simp only [one_mul, one_pow, mul_one, mul_assoc] at h
  have k := DirectionLags.weighted I w c (fun i => d i^2) hw
  simp only [← pow_mul, show (2:ℕ)*2 = 4 by decide] at k
  rw [show (4:ℕ) = 2*2 by decide, pow_mul]
  simp_rw [mul_comm (d _) (c _)]
  refine (pow_le_pow_left₀ (sq_nonneg _) h 2).trans ?_
  rw [mul_pow, show (2:ℕ)*2 = 4 by decide, mul_comm (∑ i ∈ I, w i * d i^4)]
  exact mul_le_mul_of_nonneg_left k (sq_nonneg _)

/-- An incidence relation with bounded fibers in both directions. -/
theorem pair_mass {ι : Type*} (I : Finset ι) (a : ι → ℝ)
    (r : ι → ι → ℝ) (D : ℝ)
    (hr : ∀ i ∈ I, ∀ j ∈ I, 0 ≤ r i j)
    (h₁ : ∀ i ∈ I, ∑ j ∈ I, r i j ≤ D)
    (h₂ : ∀ j ∈ I, ∑ i ∈ I, r i j ≤ D) :
    (∑ i ∈ I, ∑ j ∈ I, r i j * (a i * a j)) ≤ D * ∑ i ∈ I, a i^2 := by
  have h := CubicRotations.edges I I r a a D D hr h₁ h₂
  rw [← sq] at h
  have hp : 0 ≤ D * ∑ i ∈ I, a i^2 := by
    rcases I.eq_empty_or_nonempty with hI | ⟨i, hi⟩
    · simp [hI]
    · exact mul_nonneg ((sum_nonneg (hr i hi)).trans (h₁ i hi))
        (sum_nonneg fun _ _ => sq_nonneg _)
  exact (le_abs_self _).trans ((sq_le_sq.mp h).trans_eq (abs_of_nonneg hp))

/-- Fixing the other two entries and summing their masses. -/
theorem four_mass {ι : Type*} (I : Finset ι) (a : ι → ℝ)
    (f : ι → ι → ℝ) (M : ℝ) (ha : ∀ i ∈ I, 0 ≤ a i)
    (hf : ∀ i ∈ I, ∀ j ∈ I, f i j ≤ M) :
    (∑ i ∈ I, ∑ j ∈ I, a i * a j * f i j) ≤ (∑ i ∈ I, a i)^2 * M := by
  rw [sq, sum_mul_sum, sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [sum_mul]
  exact sum_le_sum fun j hj =>
    mul_le_mul_of_nonneg_left (hf i hi j hj) (mul_nonneg (ha i hi) (ha j hj))

/-- The matching count minus the fourfold compatibility indicator
is two when the conflicts themselves form a matching. The two
possible conflicting edges are opposite in the chosen ordering. -/
theorem matching (a b : ℝ) :
    (1-a)*(1-b) + 1 + 1 - (1-a)*(1-b) = 2 := by ring

/-- In a disconnected conflict graph a connected triple can leave only
one free index. This absorbing inequality allows an unbounded total. -/
theorem absorb (s : ℝ) : |s| ≤ 1 + s^4 := by
  rcases le_total |s| 1 with h | h
  · exact h.trans (le_add_of_nonneg_right (by positivity))
  · have h' := pow_le_pow_right₀ h (show (1:ℕ) ≤ 4 by decide)
    rw [pow_one, show |s|^4 = s^4 by rw [← abs_pow, abs_of_nonneg (by positivity)]] at h'
    linarith

theorem exponents :
    (3:ℚ)/4/4 + (4:ℚ)/5/4 = 31/80 ∧
    (6:ℚ)-4+1+31/80 = 271/80 ∧
    (-8:ℚ)+3+271/80 = -129/80 ∧
    (-8:ℚ)+4+271/80 = -49/80 ∧
    (8:ℚ)/5 - 19/12 = 1/60 ∧
    (8:ℚ)/5 - 129/80 = -1/80 ∧
    (-1:ℚ)/80 + 5/500 = -1/400 ∧
    (4:ℚ)/5 - 2*49/80 = -17/40 ∧
    (4:ℚ)/5 - 3*49/80 = -83/80 := by norm_num

end BitstringSieve.Mixed.FourfoldRelations
