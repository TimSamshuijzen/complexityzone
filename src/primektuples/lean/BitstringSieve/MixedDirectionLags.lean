import BitstringSieve.MixedDirectionCycles

/-!
Finite steps for DIRECTION_LAGS.md. Trace estimates, lattice and multiplicity
bounds, moment inputs and asymptotic statements are outside Lean.
-/
open Finset
namespace BitstringSieve.Mixed.DirectionLags

/-- Weighted Cauchy with a nonnegative mass, without normalizing the mass. -/
theorem weighted {ι : Type*} (I : Finset ι) (w u v : ι → ℝ)
    (hw : ∀ i ∈ I, 0 ≤ w i) :
    (∑ i ∈ I, w i * (u i * v i))^2 ≤
      (∑ i ∈ I, w i * (u i)^2) * ∑ i ∈ I, w i * (v i)^2 := by
  have h := sum_mul_sq_le_sq_mul_sq I
    (fun i => Real.sqrt (w i) * u i) (fun i => Real.sqrt (w i) * v i)
  have e (i) (hi : i ∈ I) (a b : ℝ) :
      Real.sqrt (w i) * a * (Real.sqrt (w i) * b) = w i * (a*b) := by
    rw [mul_mul_mul_comm, Real.mul_self_sqrt (hw i hi)]
  simp only [sq] at h ⊢
  have g (a b : ι → ℝ) :
      (∑ i ∈ I, Real.sqrt (w i) * a i * (Real.sqrt (w i) * b i)) =
       ∑ i ∈ I, w i * (a i * b i) := sum_congr rfl fun i hi => e i hi _ _
  rw [g u v, g u u, g v v] at h
  exact h

/-- Interpolate the first and third absolute moments in the same measure. -/
theorem first_third {ι : Type*} (I : Finset ι) (w a : ι → ℝ)
    (hw : ∀ i ∈ I, 0 ≤ w i) :
    (∑ i ∈ I, w i * (a i)^2)^2 ≤
      (∑ i ∈ I, w i * |a i|) * ∑ i ∈ I, w i * |a i|^3 := by
  have h := weighted I (fun i => w i * |a i|) (fun _ => 1) (fun i => |a i|)
    (fun i hi => mul_nonneg (hw i hi) (abs_nonneg _))
  simp only [one_mul, one_pow, mul_one, mul_assoc, ← sq, sq_abs] at h
  have e (i : ι) : |a i|^3 = |a i| * (a i)^2 := by
    rw [show (3:ℕ) = 2+1 by decide, pow_succ, sq_abs, mul_comm]
  simp only [e]
  exact h

/-- The product of rectangle averages is controlled by their fourth moments. -/
theorem fourth_control (x y : ℝ) : 2 * (x*y)^2 ≤ x^4 + y^4 := by
  nlinarith [sq_nonneg (x^2-y^2)]

/-- Bound the scale average for all ordered pairs at one direction. -/
theorem scale_energy {ι κ : Type*} (I : Finset ι) (J : Finset κ)
    (w : κ → ℝ) (hw : ∀ k ∈ J, 0 ≤ w k) (a : ι → κ → ℝ) :
    (∑ i ∈ I, ∑ j ∈ I, (∑ k ∈ J, w k * |a i k * a j k|)^2) ≤
      (∑ i ∈ I, ∑ k ∈ J, w k * (a i k)^2)^2 := by
  let H := fun i => ∑ k ∈ J, w k * (a i k)^2
  calc
    _ ≤ ∑ i ∈ I, ∑ j ∈ I, H i * H j := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      simpa only [H, abs_mul, sq_abs] using
        weighted J w (fun k => |a i k|) (fun k => |a j k|) hw
    _ = _ := by simp only [H, ← mul_sum, ← sum_mul, sq]

/-- Combine a uniform bound for each direction with the total energy. -/
theorem direction_energy {ι : Type*} (I : Finset ι) (H : ι → ℝ) (U : ℝ)
    (h : ∀ i ∈ I, 0 ≤ H i ∧ H i ≤ U) :
    (∑ i ∈ I, (H i)^2) ≤ U * ∑ i ∈ I, H i := by
  rw [mul_sum]
  exact sum_le_sum fun i hi => by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (h i hi).2 (h i hi).1

/-- A different direction relation may be chosen at each block. -/
theorem restricted_pairs {ι κ : Type*} (B : Finset ι) (T : Finset κ)
    (M : ι → κ → κ → ℝ) (z : ι → κ → ℝ) (L : ℝ)
    (hn : ∀ b ∈ B, ∀ t ∈ T, ∀ u ∈ T, 0 ≤ M b t u)
    (hr : ∀ b ∈ B, ∀ t ∈ T, ∑ u ∈ T, M b t u ≤ L)
    (hc : ∀ b ∈ B, ∀ u ∈ T, ∑ t ∈ T, M b t u ≤ L) :
    (∑ b ∈ B, ∑ t ∈ T, ∑ u ∈ T, M b t u * |z b t * z b u|) ≤
      L * ∑ t ∈ T, ∑ b ∈ B, (z b t)^2 := by
  conv_rhs => rw [sum_comm, mul_sum]
  refine sum_le_sum fun b hb => ?_
  simpa only [one_mul] using DirectionCycles.incident_mass T (M b) (fun _ => 1)
    (z b) L (hn b hb) (by simpa using hr b hb) (by simpa using hc b hb)

/-- A relative multiplier specifies a permutation of the projective parameter. -/
theorem multiplier {ι G : Type*} [Group G] (f : ι ≃ G) (r : G) (t u : ι) :
    f u / f t = r ↔ u = f.symm (r * f t) := by
  rw [Equiv.eq_symm_apply, div_eq_mul_inv]
  constructor
  · intro h
    rw [← h, inv_mul_cancel_right]
  · intro h
    rw [h, mul_inv_cancel_right]

/-- The sum over all relative multipliers recovers the square of the sum. -/
theorem lag_sum {G : Type*} [Group G] [Fintype G] (z : G → ℝ) :
    (∑ r : G, ∑ g : G, z g * z (r*g)) = (∑ g : G, z g)^2 := by
  rw [sum_comm, sq, sum_mul]
  refine sum_congr rfl fun g _ => ?_
  rw [← mul_sum]
  exact congrArg (fun x => z g*x) (Equiv.sum_comp (Equiv.mulRight g) z)

/-- Inverting a lag leaves its real correlation unchanged. -/
theorem lag_reverse {G : Type*} [Group G] [Fintype G] (z : G → ℝ) (r : G) :
    (∑ g, z g * z (r⁻¹*g)) = ∑ g, z g * z (r*g) := by
  conv_lhs => rw [← Equiv.sum_comp (Equiv.mulLeft r) (fun g => z g * z (r⁻¹*g))]
  simp [mul_comm (z _) (z _)]

/-- Every lag is bounded by the identity correlation. -/
theorem lag_bound {G : Type*} [Group G] [Fintype G] (z : G → ℝ) (r : G) :
    |∑ g, z g * z (r*g)| ≤ ∑ g, (z g)^2 := by
  have h := sum_mul_sq_le_sq_mul_sq (univ : Finset G) z (fun g => z (r*g))
  have e : (∑ g, (z (r*g))^2) = ∑ g, (z g)^2 :=
    Equiv.sum_comp (Equiv.mulLeft r) (fun g => (z g)^2)
  rw [e, ← sq] at h
  exact le_of_sq_le_sq (by rwa [sq_abs]) (sum_nonneg fun _ _ => sq_nonneg _)

/-- The four exponents for the anchored moment, the direction relation,
the parallel cells and the rational height cutoff. -/
theorem exponents :
    ((4:ℚ)+17/6)/2 = 41/12 ∧
    (-4:ℚ)+41/12 = -7/12 ∧
    (-(2:ℚ)-3-1/18)/2 + 2 = -19/36 ∧
    2*(7:ℚ)/24 = 7/12 := by norm_num

end BitstringSieve.Mixed.DirectionLags
