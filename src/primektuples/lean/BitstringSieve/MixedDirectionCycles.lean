import BitstringSieve.MixedPartialTriples

/-!
Finite steps for DIRECTION_CYCLES.md. The geometric inputs, analytic
estimates and combinatorial counts in the note are outside Lean.
-/
open Finset
namespace BitstringSieve.Mixed.DirectionCycles

/-- All three tests and the class restriction are taken at their own positions. -/
theorem weighted_cycle (a b c s t u : ℝ) :
    a*((t+u-2*s)/3) + b*((u+s-2*t)/3) + c*((s+t-2*u)/3) =
    s*((b+c-2*a)/3) + t*((c+a-2*b)/3) + u*((a+b-2*c)/3) := by ring

/-- Split the two directed edges according to the partner's class mask. -/
theorem split_edges (a s t u m n : ℝ) :
    a*((t+u-2*s)/3) = a*(m*(t-s)+n*(u-s))/3 +
      a*((1-m)*(t-s)+(1-n)*(u-s))/3 := by ring

/-- Homogeneous coordinates of a partner direction, including vertical directions. -/
theorem partner {F : Type*} [Field F] (x y u v a b r : F) :
    y*(u*a-r*x*b)-x*(v*a-r*y*b) = (y*u-x*v)*a ∧
    v*(u*a-r*x*b)-u*(v*a-r*y*b) = (y*u-x*v)*r*b := by
  constructor <;> ring

/-- Distinct rotated poles remain distinct after common scaling. -/
theorem poles {F : Type*} [Field F] (c x u r s : F)
    (hc : c ≠ 0) (hx : x ≠ 0) (hu : u ≠ 0) (hrs : r ≠ s) :
    c*r*(u/x) ≠ c*s*(u/x) := by
  exact fun h => hrs (mul_left_cancel₀ hc (mul_right_cancel₀ (div_ne_zero hu hx) h))

/-- The nonzero mixed second moment with independent, centered masked traces. -/
theorem variance {ι : Type*} (I : Finset ι) (a b c : ι → ℝ) (N : ℝ)
    (ha : ∑ i ∈ I, (a i)^2 = 2*N) (hb : ∑ i ∈ I, (b i)^2 = 2*N)
    (hc : ∑ i ∈ I, (c i)^2 = 2*N) (hab : ∑ i ∈ I, a i*b i = 0)
    (hac : ∑ i ∈ I, a i*c i = 0) (hbc : ∑ i ∈ I, b i*c i = 0) :
    (∑ i ∈ I, ((b i+c i-2*a i)/3)^2) = 4*N/3 := by
  have e (i : ι) : ((b i+c i-2*a i)/3)^2 =
      (4*(a i)^2+(b i)^2+(c i)^2-4*(a i*b i)-4*(a i*c i)+2*(b i*c i))/9 := by ring
  simp only [e, ← sum_div, sum_add_distrib, sum_sub_distrib, ← mul_sum,
    ha, hb, hc, hab, hac, hbc]
  ring

/-- The full Cartesian product expansion of a power of a finite sum. -/
theorem expand {G : Type*} [Fintype G] (g : G → ℝ) (t : ℕ) :
    (∑ x, g x)^t = ∑ x : Fin t → G, ∏ j, g (x j) := by
  classical
  simpa using (Fintype.prod_sum (κ := fun _ : Fin t => G) (fun _ x => g x))

/-- Exchange shifts and summation variables for homogeneous-lift moments.
The identity itself holds for any real function on a finite abelian group. -/
theorem exchange {G : Type*} [AddCommGroup G] [Fintype G] (f : G → ℝ) (s t : ℕ) :
    (∑ h : Fin s → G, (∑ x : G, ∏ i, f (x+h i))^t) =
    ∑ y : Fin t → G, (∑ x : G, ∏ j, f (x+y j))^s := by
  classical
  simp only [expand]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun h _ => ?_
  rw [prod_comm]
  simp only [add_comm]

/-- Each shift gives exactly the same sum, before enlarging the box. -/
theorem translate {G : Type*} [AddCommGroup G] [Fintype G] (f : G → ℝ) (h : G) :
    (∑ x, f (x+h)) = ∑ x, f x := Equiv.sum_comp (Equiv.addRight h) f

/-- Pull a nonzero common scale off a translate. -/
theorem homogeneous {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (f : V → ℝ) (a : F) (ha : a ≠ 0) (hf : ∀ v, f (a • v) = f v) (x h : V) :
    f (x+a • h) = f (a⁻¹ • x+h) := by
  rw [← hf (a⁻¹ • x+h), smul_add, smul_inv_smul₀ ha]

/-- The Cauchy step for the signed family with a common bounded test. -/
theorem gram {ι κ : Type*} (I : Finset ι) (J : Finset κ)
    (w : ι → κ → ℝ) (f : κ → ℝ) (a : ι → ℝ) :
    (∑ i ∈ I, a i*∑ x ∈ J, w i x*f x)^2 ≤
    (∑ i ∈ I, ∑ j ∈ I, a i*a j*∑ x ∈ J, w i x*w j x) * ∑ x ∈ J, (f x)^2 := by
  have h := sum_mul_sq_le_sq_mul_sq J (fun x => ∑ i ∈ I, a i*w i x) f
  have e : (∑ i ∈ I, a i*∑ x ∈ J, w i x*f x) =
      ∑ x ∈ J, (∑ i ∈ I, a i*w i x)*f x := by
    simp only [mul_sum, sum_mul, mul_assoc]
    rw [sum_comm]
  have e' : (∑ i ∈ I, ∑ j ∈ I, a i*a j*∑ x ∈ J, w i x*w j x) =
      ∑ x ∈ J, (∑ i ∈ I, a i*w i x)^2 := by
    simp only [sq, sum_mul, mul_sum]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun x _ => ?_
    ring
  rw [e, e']
  exact h

/-- Small row and column masses bound the cost of selected sample pairs.
For a probability mass p, take M i j = p i * p j on the selected set. -/
theorem incident_mass {ι : Type*} (I : Finset ι) (M : ι → ι → ℝ) (p y : ι → ℝ)
    (d : ℝ) (hn : ∀ i ∈ I, ∀ j ∈ I, 0 ≤ M i j)
    (hr : ∀ i ∈ I, ∑ j ∈ I, M i j ≤ d * p i)
    (hc : ∀ j ∈ I, ∑ i ∈ I, M i j ≤ d * p j) :
    (∑ i ∈ I, ∑ j ∈ I, M i j * |y i * y j|) ≤ d * ∑ i ∈ I, p i * (y i)^2 := by
  have row : (∑ i ∈ I, ∑ j ∈ I, M i j * (y i)^2) ≤ d * ∑ i ∈ I, p i * (y i)^2 := by
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [← sum_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hr i hi) (sq_nonneg _)
  have col : (∑ i ∈ I, ∑ j ∈ I, M i j * (y j)^2) ≤ d * ∑ i ∈ I, p i * (y i)^2 := by
    rw [sum_comm, mul_sum]
    refine sum_le_sum fun j hj => ?_
    rw [← sum_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hc j hj) (sq_nonneg _)
  calc
    _ ≤ ∑ i ∈ I, ∑ j ∈ I, (M i j * (y i)^2 + M i j * (y j)^2)/2 := by
      refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
      rw [← mul_add, mul_div_assoc]
      apply mul_le_mul_of_nonneg_left _ (hn i hi j hj)
      rw [abs_mul]
      nlinarith [sq_nonneg (|y i| - |y j|), sq_abs (y i), sq_abs (y j)]
    _ ≤ _ := by
      simp only [← sum_div, sum_add_distrib]
      linarith

/-- Factor accounting for the two exceptional strata and the sixth moment. -/
theorem strata :
    4 + 2*3 = 10 ∧ 2 + 2*4 = 10 ∧ 10 - 3 = 7 ∧
    8 + 6 = 14 ∧ 7 + 9 = 16 ∧ 4 + 12 = 16 ∧ 16 - 2*3 = 10 ∧
    4 + 12 = 6 + 10 ∧ 8 + 6 ≤ 4 + 12 := by decide

/-- Conversion from the square to the band and then to the K scale. -/
theorem exponents :
    (1:ℚ)/6 + (1/4)/6 = 5/24 ∧ (5:ℚ)/24 + (3/2)/2 - 1 = -1/24 ∧
    (4:ℚ)*(-1/24) = -1/6 ∧ (12:ℚ)+4-1/6-16 = -1/6 ∧
    (3:ℚ)/2+12/2-16 = -17/2 ∧
    -(4:ℚ)-6+6+17/6 = -7/6 := by norm_num

end BitstringSieve.Mixed.DirectionCycles
