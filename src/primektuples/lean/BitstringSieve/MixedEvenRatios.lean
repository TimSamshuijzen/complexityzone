import BitstringSieve.MixedConstantDirection

/-!
Finite steps of EVEN_RATIOS.md. The geometric estimates, lattice counts
and distribution of generators are outside Lean.
-/
open Finset
namespace BitstringSieve.Mixed.EvenRatios

/-- Two different fixed column triples can use different functions. -/
theorem slice_exchange {ι κ δ : Type*} (I : Finset ι) (J : Finset κ)
    (D : Finset δ) (a : ι → δ → ℝ) (b : κ → δ → ℝ) :
    (∑ i ∈ I, ∑ j ∈ J, (∑ u ∈ D, a i u*b j u)^2) =
      ∑ u ∈ D, ∑ v ∈ D, (∑ i ∈ I, a i u*a i v)*(∑ j ∈ J, b j u*b j v) := by
  simp only [sq, sum_mul_sum]
  conv_lhs =>
    arg 2
    ext i
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  conv_lhs =>
    arg 2
    ext i
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

/-- Domination by the two same-slice energies. -/
theorem cross_bound {ι : Type*} (D : Finset ι) (a b : ι → ℝ) (M : ℝ)
    (ha : ∑ i ∈ D, a i^2 ≤ M) (hb : ∑ i ∈ D, b i^2 ≤ M) :
    ∑ i ∈ D, a i*b i ≤ M := by
  have h : ∑ i ∈ D, 2*(a i*b i) ≤ ∑ i ∈ D, (a i^2+b i^2) := by
    refine sum_le_sum fun i _ => ?_
    nlinarith [sq_nonneg (a i-b i)]
  rw [← mul_sum, sum_add_distrib] at h
  linarith

/-- In a distinct triple a cross-index match pins down the dilation ratio. -/
theorem forced_ratio {F : Type*} [Field F] (u v x y : F)
    (hu : u ≠ 0) (hxy : x ≠ y) (h : u*x = v*y) :
    y ≠ 0 ∧ v/u = x/y := by
  have hy : y ≠ 0 := by
    intro he
    rw [he, mul_zero] at h
    exact hxy (((mul_eq_zero.mp h).resolve_left hu).trans he.symm)
  exact ⟨hy, (div_eq_div_iff hu hy).2 (by rw [mul_comm x u, h])⟩

/-- One scalar component of the autocorrelation grouped by character ratio. -/
theorem ratio_expansion {G : Type*} [CommGroup G] [Fintype G]
    (b E : G → ℂ) (hm : ∀ u v, E (u*v) = E u*E v)
    (hu : ∀ u, star (E u)*E u = 1) :
    (∑ u, (∑ v, star (b v)*b (u*v))*E u) =
      star (∑ v, b v*E v)*(∑ w, b w*E w) := by
  simp only [star_sum, star_mul, sum_mul, mul_sum]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  refine Fintype.sum_equiv (Equiv.mulRight v) _ _ fun u => ?_
  change star (b v)*b (u*v)*E u = star (E v)*star (b v)*(b (u*v)*E (u*v))
  rw [hm]
  calc
    _ = star (b v)*b (u*v)*E u*(star (E v)*E v) := by rw [hu, mul_one]
    _ = _ := by ring

/-- An interval of powers, including a nonzero starting index. -/
theorem geometric_interval (z : ℂ) (a m : ℕ) :
    (∑ k ∈ range m, z^(a+k))*(z-1) = z^a*(z^m-1) := by
  simp only [pow_add, ← mul_sum, mul_assoc, geom_sum_mul]

/-- Remove the prescribed dilation before taking absolute values.
The normalization by the group order is left outside both sums. -/
theorem origin_split {ι κ : Type*} [DecidableEq ι] (D : Finset ι) (J : Finset κ)
    (o : ι) (ho : o ∈ D) (f : ι → ℂ) (E : κ → ι → ℂ)
    (h : ∀ k ∈ J, E k o = 1) :
    (∑ k ∈ J, ∑ j ∈ D, f j*E k j) - (J.card : ℂ)*f o =
      ∑ j ∈ D.erase o, f j*(∑ k ∈ J, E k j) := by
  rw [sum_comm]
  simp_rw [← mul_sum]
  rw [sum_erase_eq_sub ho]
  have he : (∑ k ∈ J, E k o) = (J.card : ℂ) := by
    rw [sum_congr rfl h, sum_const, nsmul_eq_mul, mul_one]
  rw [he, mul_comm (f o)]

/-- Each mode may select its own interval after seeing the coefficients. -/
theorem simultaneous {ι κ δ : Type*} (I : Finset ι) (D : Finset κ)
    (J : ι → Finset δ) (f : ι → κ → ℂ) (E : δ → κ → ℂ) (w : κ → ℝ)
    (h : ∀ i ∈ I, ∀ j ∈ D, ‖∑ k ∈ J i, E k j‖ ≤ w j) :
    (∑ i ∈ I, ‖∑ j ∈ D, f i j*(∑ k ∈ J i, E k j)‖) ≤
      ∑ j ∈ D, (∑ i ∈ I, ‖f i j‖)*w j := by
  simp_rw [sum_mul]
  rw [sum_comm (s := D)]
  refine sum_le_sum fun i hi => (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (h i hi j hj) (norm_nonneg _)

/-- Averaging the cost over generators once for all choices of intervals. -/
theorem mean_cost {ι κ : Type*} (U : Finset ι) (D : Finset κ)
    (f : κ → ℝ) (w : ι → κ → ℝ) (L : ℝ) (hf : ∀ j ∈ D, 0 ≤ f j)
    (hw : ∀ j ∈ D, ∑ a ∈ U, w a j ≤ L) :
    (∑ a ∈ U, ∑ j ∈ D, f j*w a j) ≤ (∑ j ∈ D, f j)*L := by
  rw [sum_comm, sum_mul]
  refine sum_le_sum fun j hj => ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (hw j hj) (hf j hj)

/-- The unrestricted sum can survive every centered interval test. -/
theorem point_mass {ι κ : Type*} [DecidableEq ι] (D : Finset ι) (J : Finset κ)
    (o : ι) (ho : o ∈ D) (c : ℂ) (E : κ → ι → ℂ)
    (h : ∀ k ∈ J, E k o = 1) :
    (∑ k ∈ J, ∑ j ∈ D, (if j = o then c else 0)*E k j) = (J.card : ℂ)*c := by
  simp only [ite_mul, zero_mul, sum_ite_eq', if_pos ho]
  calc
    _ = ∑ _k ∈ J, c := sum_congr rfl fun k hk => by rw [h k hk, mul_one]
    _ = _ := by rw [sum_const, nsmul_eq_mul]

/-- Pairing all ratios from a single interval gives a square at each dilation. -/
theorem window_square {ι κ : Type*} (D : Finset ι) (J : Finset κ)
    (f : ι → ℂ) (E : κ → ι → ℂ) :
    (∑ k ∈ J, ∑ l ∈ J, ∑ j ∈ D, f j * (E k j * star (E l j))) =
      ∑ j ∈ D, f j * ((∑ k ∈ J, E k j) * star (∑ l ∈ J, E l j)) := by
  conv_lhs =>
    arg 2
    ext k
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [star_sum, sum_mul_sum]
  simp only [mul_sum]

/-- Every single ordering bounds the prescribed value from above. -/
theorem window_majorant {ι κ : Type*} (D : Finset ι) (J : Finset κ)
    (o : ι) (ho : o ∈ D) (f : ι → ℝ) (E : κ → ι → ℂ)
    (hf : ∀ j ∈ D, 0 ≤ f j) (h : ∀ k ∈ J, E k o = 1) :
    (J.card : ℝ)^2*f o ≤ ∑ j ∈ D, f j * ‖∑ k ∈ J, E k j‖^2 := by
  have he : (∑ k ∈ J, E k o) = (J.card : ℂ) := by
    rw [sum_congr rfl h, sum_const, nsmul_eq_mul, mul_one]
  calc
    _ = f o * ‖∑ k ∈ J, E k o‖^2 := by rw [he, Complex.norm_natCast, mul_comm]
    _ ≤ _ := single_le_sum (f := fun j => f j * ‖∑ k ∈ J, E k j‖^2)
      (fun j hj => mul_nonneg (hf j hj) (sq_nonneg _)) ho

theorem exponents :
    (4:ℚ)/5*6 = 24/5 ∧
    (2:ℚ) + 4/5*(9/2-1) = 24/5 ∧
    (6:ℚ) + 24/5 = 54/5 ∧
    (10:ℚ) + 2/5 ≤ 54/5 ∧
    (54:ℚ)/5 + 8 - 8 - 4 - 8 = -6/5 ∧
    -(6:ℚ)/5 - 4 = -26/5 := by norm_num

end BitstringSieve.Mixed.EvenRatios
