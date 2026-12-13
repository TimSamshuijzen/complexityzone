import BitstringSieve.MixedGapAverages

/-!
Finite algebra in QUARTIC_FIBRES.md. The surface resolution, trace
formula and integer box estimates are outside Lean.
-/
open Finset
namespace BitstringSieve.Mixed.QuarticFibres

/-- At the zero level a signed square-root collision would force
a repeated corner across the two diagonals. -/
theorem signed_roots {F : Type*} [Field F] (a b c d : F) (h2 : (2 : F) ≠ 0)
    (hs : a^2+b^2 = c^2+d^2) (hz : a+b+c+d = 0) :
    a^2 = c^2 ∨ a^2 = d^2 := by
  have hp : (a+c)*(a+d) = 0 := by
    apply mul_left_cancel₀ h2
    linear_combination hs + (a-b+c+d)*hz
  rcases mul_eq_zero.mp hp with hc | hd
  · left
    linear_combination (a-c)*hc
  · right
    linear_combination (a-d)*hd

/-- An orbit on which both linear and reciprocal phases vanish
has p more terms in its character sum than the zero Kloosterman value. -/
theorem omitted_orbits (p u c : ℤ) :
    c*(p-1) - (u-c) = p*c-u := by ring

/-- On a nonzero level the putative radical is transverse to the
hyperplane of variations with sum zero. -/
theorem transverse {F : Type*} [Field F] {ι : Type*} (I : Finset ι)
    (w v : ι → F) (r : F) (hw : ∑ i ∈ I, w i = 1)
    (hv : ∑ i ∈ I, v i = 0) (h : ∀ i ∈ I, v i = r*w i) : r = 0 := by
  rw [sum_congr rfl h, ← mul_sum, hw, mul_one] at hv
  exact hv

/-- The diagonal split of the two reciprocal terms. -/
theorem pair_equation {F : Type*} [Field F] (a b u z q : F)
    (hq : q ≠ 0) (hr : 1-q ≠ 0) :
    u*z = a/q+b/(1-q) ↔ u*z*q^2-(u*z+a-b)*q+a = 0 := by
  field_simp
  constructor <;> intro h <;> linear_combination -h

/-- The two equal diagonal sums give a single phase. -/
theorem shared_phase {F : Type*} [Field F] (a b c d u n : F)
    (hs : a+b = c+d) (hu : u ≠ 0) (hv : n-u ≠ 0) :
    (a+b)/u + (c+d)/(n-u) = (a+b)*n/(u*(n-u)) := by
  rw [hs]
  field_simp
  ring

/-- Intersection matrix rank from the three Petersen eigenspaces. -/
theorem boundary_rank :
    (2*1+2*5+4 : ℕ) = 16 ∧ (22:ℕ)-16 = 6 := by norm_num

/-- Count projective boundary points by the size of their support. -/
theorem boundary (p : ℤ) : 10*(p-2)+10 = 10*p-10 := by ring

/-- Over a rational extra node the blowup adds p points.
The trace includes the corresponding Tate class. -/
theorem torus_count (p n t : ℤ) :
    1+p^2+16*p+n*p+t-(10+n)*p-(10*p-10) = p^2-4*p+11+t := by ring

/-- The four-corner product after removal of the constant part of
the nonzero level counts. Here a is the elliptic trace. -/
theorem elliptic_term (p a : ℤ) :
    let U := p^2-3*p+3
    let C := p-5-a
    (p*C-U) - (U-C) + (p^2-4*p+11) = -2*p-(p+1)*a := by
  dsimp
  ring

theorem trace_mass (p a : ℤ) :
    let U := p^2-3*p+3
    let C := p-5-a
    (p-1)^3-U-(U-C)-(p-1)*(p^2-4*p+11) = -5*p-1-a := by
  dsimp
  ring

/-- Squared norm of a finite transform from its column correlations. -/
theorem transform_energy {ι κ : Type*} [DecidableEq ι] (I : Finset ι)
    (T : Finset κ) (f : κ → ι → ℝ) (y : ι → ℝ) (p c : ℝ)
    (hf : ∀ i ∈ I, ∀ j ∈ I, (∑ t ∈ T, f t i*f t j) =
       (if i = j then p else 0) - c) :
    (∑ t ∈ T, (∑ i ∈ I, y i*f t i)^2) =
       p * (∑ i ∈ I, y i^2) - c * (∑ i ∈ I, y i)^2 := by
  calc
    _ = ∑ i ∈ I, ∑ j ∈ I, y i*y j*(∑ t ∈ T, f t i*f t j) := by
      simp only [sq, sum_mul, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
      exact sum_congr rfl fun j _ => sum_congr rfl fun t _ => by ring
    _ = ∑ i ∈ I, (p*y i^2 - c*y i*(∑ j ∈ I, y j)) := by
      refine sum_congr rfl fun i hi => ?_
      calc
        _ = ∑ j ∈ I, ((if i = j then p*y i^2 else 0) - c*y i*y j) := by
          refine sum_congr rfl fun j hj => ?_
          rw [hf i hi j hj]
          split
          · next he =>
              rw [he]
              ring
          · ring
        _ = _ := by rw [sum_sub_distrib, sum_ite_eq, if_pos hi, ← mul_sum]
    _ = _ := by rw [sum_sub_distrib, ← mul_sum, ← sum_mul, ← mul_sum, sq, mul_assoc]

/-- Lift an inverse difference to a product of two integers. -/
theorem divisor_lift (q x y a m : ℤ) (he : q*x*y-a*(y-x) = m) :
    (q*x-a)*(q*y+a) = q*m-a^2 := by linear_combination q*he

/-- A common set of low multiplicity differences controls the fourth moment. -/
theorem difference_energy {ι : Type*} (I : Finset ι) (m : ι → ℝ)
    (h : ℝ) (hm : ∀ i ∈ I, 0 ≤ m i) (hu : ∀ i ∈ I, m i ≤ h) :
    (∑ i ∈ I, m i^2) ≤ h*∑ i ∈ I, m i := by
  rw [mul_sum]
  exact sum_le_sum fun i hi => by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hu i hi) (hm i hi)

/-- Two applications of Cauchy on the part supported in a sparse set. -/
theorem sparse {ι : Type*} (I : Finset ι) (y w : ι → ℝ) :
    (∑ i ∈ I, y i*w i)^4 ≤ (∑ i ∈ I, y i^2)^2 *
      ((I.card : ℝ) * (∑ i ∈ I, w i^4)) := by
  have h := pow_le_pow_left₀ (sq_nonneg _) (sum_mul_sq_le_sq_mul_sq I y w) 2
  rw [← pow_mul, mul_pow] at h
  have g := sum_mul_sq_le_sq_mul_sq I (fun _ => (1:ℝ)) (fun i => w i^2)
  simp only [one_mul, one_pow, ← pow_mul, show 2*2 = 4 by decide,
    sum_const, nsmul_eq_mul, mul_one] at g
  exact h.trans (mul_le_mul_of_nonneg_left g (sq_nonneg _))

theorem sparse_exponent (b : ℝ) :
    -1/4 + (b-1)/4 + 1/16 = -1/4 + (b-3/4)/4 := by ring

end BitstringSieve.Mixed.QuarticFibres
