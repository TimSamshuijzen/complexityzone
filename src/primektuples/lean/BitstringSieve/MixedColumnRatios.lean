import BitstringSieve.MixedPrimeSquares

/-!
Finite inequalities used in COLUMN_RATIOS.md. The curve argument,
the lattice count and the trace-function estimates are outside Lean.
-/
open Finset
namespace BitstringSieve.Mixed.ColumnRatios

/-- Dual fourth-power inequality by two applications of Cauchy. -/
theorem dual_fourth {ι : Type*} (I : Finset ι) (a b : ι → ℝ) :
    (∑ i ∈ I, a i * b i^3)^4 ≤ (∑ i ∈ I, a i^4) * (∑ i ∈ I, b i^4)^3 := by
  have h := sum_mul_sq_le_sq_mul_sq I (fun i => a i*b i) (fun i => b i^2)
  have g := sum_mul_sq_le_sq_mul_sq I (fun i => a i^2) (fun i => b i^2)
  simp only [← pow_mul, show 2*2 = 4 by decide] at h g
  simp only [mul_assoc, show ∀ x : ℝ, x*x^2 = x^3 from fun x => by ring, mul_pow] at h
  have hh := pow_le_pow_left₀ (sq_nonneg _) h 2
  rw [← pow_mul, mul_pow] at hh
  refine hh.trans ?_
  exact (mul_le_mul_of_nonneg_right g (sq_nonneg _)).trans_eq (by ring)

/-- Taking a fourth norm before averaging the column pairs. -/
theorem shared_columns {ι κ : Type*} (I : Finset ι) (J : Finset κ)
    (f : ι → κ → ℝ) (d : ι → ℝ) (hd : ∀ i ∈ I, 0 ≤ d i)
    (hb : ∀ i ∈ I, ∑ j ∈ J, f i j^4 ≤ d i^4) :
    (∑ j ∈ J, (∑ i ∈ I, f i j)^4) ≤ (∑ i ∈ I, d i)^4 := by
  let b := fun j => ∑ i ∈ I, f i j
  let X := ∑ j ∈ J, b j^4
  have hx : 0 ≤ X := sum_nonneg fun _ _ => by positivity
  let Z := Real.sqrt (Real.sqrt (X^3))
  have hz : Z^4 = X^3 := by
    rw [show (4:ℕ) = 2*2 by decide, pow_mul]
    unfold Z
    rw [Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
  have hs : X ≤ (∑ i ∈ I, d i)*Z := by
    calc
      X = ∑ j ∈ J, ∑ i ∈ I, f i j * b j^3 := by
        refine sum_congr rfl fun j _ => ?_
        rw [← sum_mul]
        change b j^4 = b j * b j^3
        ring
      _ ≤ _ := by
        rw [sum_comm, sum_mul]
        refine sum_le_sum fun i hi => ?_
        have h := (dual_fourth J (f i) b).trans
          (mul_le_mul_of_nonneg_right (hb i hi) (pow_nonneg hx 3))
        apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0)
          (mul_nonneg (hd i hi) (show 0 ≤ Z from Real.sqrt_nonneg _))
        rwa [mul_pow, hz]
  change X ≤ _
  rcases hx.eq_or_lt with h | h
  · rw [← h]
    positivity
  have h4 := pow_le_pow_left₀ hx hs 4
  rw [mul_pow, hz, show X^4 = X * X^3 by ring] at h4
  exact le_of_mul_le_mul_right h4 (by positivity)

/-- The multiplicities of column ratios enter via their second moment. -/
theorem ratio_weights {ι : Type*} (I : Finset ι) (n b : ι → ℝ)
    (hn : ∀ i ∈ I, 0 ≤ n i) :
    (∑ i ∈ I, n i * b i)^4 ≤ (∑ i ∈ I, n i)^2 *
      (∑ i ∈ I, n i^2) * (∑ i ∈ I, b i^4) := by
  have h := sum_mul_sq_le_sq_mul_sq I (fun i => Real.sqrt (n i))
    (fun i => Real.sqrt (n i)*b i)
  simp only [← mul_assoc, ← sq, mul_pow] at h
  have h1 : (∑ i ∈ I, Real.sqrt (n i)^2 * b i) = ∑ i ∈ I, n i*b i :=
    sum_congr rfl fun i hi => by rw [Real.sq_sqrt (hn i hi)]
  have h2 : (∑ i ∈ I, Real.sqrt (n i)^2) = ∑ i ∈ I, n i :=
    sum_congr rfl fun i hi => Real.sq_sqrt (hn i hi)
  have h3 : (∑ i ∈ I, Real.sqrt (n i)^2 * b i^2) = ∑ i ∈ I, n i*b i^2 :=
    sum_congr rfl fun i hi => by rw [Real.sq_sqrt (hn i hi)]
  rw [h1, h2, h3] at h
  have g := sum_mul_sq_le_sq_mul_sq I n (fun i => b i^2)
  simp only [← pow_mul, show 2*2 = 4 by decide] at g
  have h4 := pow_le_pow_left₀ (sq_nonneg _) h 2
  rw [← pow_mul, mul_pow] at h4
  refine h4.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left g (sq_nonneg _)

/-- A pair of lattice vectors of the same ratio has zero determinant modulo m. -/
theorem lattice_det {R : Type*} [CommRing R] (x y u v r : R)
    (hy : y = r*x) (hv : v = r*u) : x*v-y*u = 0 := by
  rw [hy, hv]
  ring

/-- Two lattice points give a lattice vector even for translated intervals. -/
theorem difference {R : Type*} [CommRing R] (x y u v r : R)
    (hy : y = r*x) (hv : v = r*u) : y-v = r*(x-u) := by
  rw [hy, hv]
  ring

/-- The box count by determinant levels and spacing on each line. -/
theorem level_count (P m d : ℝ) (hm : 0 < m) (hd : 0 < d) (hs : d ≤ P) :
    (1+4*P*d/m)*(1+P/d) ≤ 2*P/d+8*P^2/m := by
  field_simp
  rw [mul_comm d m]
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith [mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ m+4*P*d by
    have := hd.trans_le hs
    positivity)]

/-- Scaling the two radical sums converts their derivative to the
radial derivative at (A,B). -/
theorem radial {F : Type*} [Field F] (t y z u v : F) (ht : t ≠ 0) :
    y*u+z*v = 0 ↔ (t*y)*u+(t*z)*v = 0 := by
  rw [mul_assoc, mul_assoc, ← mul_add]
  exact (mul_eq_zero.trans (or_iff_right ht)).symm

/-- If the B derivative vanishes, both separate derivatives vanish. -/
theorem singular {F : Type*} [Field F] (A B u v : F) (ha : A ≠ 0)
    (h : A*u+B*v = 0) (hv : v = 0) : u = 0 := by
  rw [hv, mul_zero, add_zero] at h
  exact (mul_eq_zero.mp h).resolve_left ha

/-- Otherwise the derivative of the ratio along the branch is zero. -/
theorem stationary {F : Type*} [Field F] (A r u v w : F)
    (ha : A ≠ 0) (hv : v ≠ 0) (h : A*u+(A*r)*v = 0)
    (hd : u+(r+A*w)*v = 0) : w = 0 := by
  have H : A^2*v*w = 0 := by linear_combination A*hd - h
  exact (mul_eq_zero.mp H).resolve_left (mul_ne_zero (pow_ne_zero _ ha) hv)

/-- A singleton on each side of an identity would force r = n² and
r m² = 1 with n,m small multiplicities. -/
theorem singleton_ratio (p m n : ℕ) (hp : 4096 < p) (hm : m ≤ 8) (hn : n ≤ 8)
    (r : ZMod p) (ha : r = (n : ZMod p)^2) (hb : r*(m : ZMod p)^2 = 1) :
    r = 1 := by
  have H : ((n^2*m^2 : ℕ) : ZMod p) = (1:ℕ) := by
    push_cast
    rw [← ha, hb]
  have hmod := (ZMod.natCast_eq_natCast_iff _ _ _).mp H
  have hle : n^2*m^2 ≤ 4096 :=
    Nat.mul_le_mul (Nat.pow_le_pow_left hn 2) (Nat.pow_le_pow_left hm 2)
  have he : n^2*m^2 = 1 := by
    simpa [Nat.ModEq, Nat.mod_eq_of_lt (hle.trans_lt hp),
      Nat.mod_eq_of_lt (show 1 < p by omega)] using hmod
  have h1 : n^2 = 1 := Nat.eq_one_of_mul_eq_one_right he
  rw [ha, ← Nat.cast_pow, h1, Nat.cast_one]

theorem singleton_free (k : ℕ) (h : 2*k ≤ 8) : 4 ≤ 8-k := by omega

theorem affine_pairs (k : ℕ) (h : 2*k ≤ 4) : 2*k ≤ 4 ∧ k ≤ 2 := by omega

theorem dimensions : (13:ℤ)-2*3 = 9-2 ∧ (13:ℤ)-2*4 = 9-4 := by norm_num

/-- Costs at primes and prime squares in logarithms. -/
theorem local_costs (s : ℝ) (hs : s ≤ 1/4) :
    1 ≤ 2-4*s ∧ 3/2-2*s ≤ 2-4*s ∧ 3-4*s ≤ 4-8*s := by
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- D is the log of the bad-prime product, a,b the logs of the
two parts of the ratio modulus, Q and P the logarithms of q and length. -/
theorem ratio_budget (s D a b Q P : ℝ) (hs : 0 ≤ s) (hu : s ≤ 1/4)
    (hd : 0 ≤ D) (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : a+2*b ≤ Q)
    (hp : s*Q ≤ P) :
    8*s*D ≤ 2*D ∧ s*a+4*s*b ≤ a+b ∧ s*a+4*s*b ≤ 2*P := by
  have h := mul_le_mul_of_nonneg_left hq hs
  have h1 := mul_nonneg (sub_nonneg.mpr hu) hd
  have h2 := mul_nonneg (sub_nonneg.mpr hu) ha
  have h3 := mul_nonneg (sub_nonneg.mpr hu) hb
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith [mul_nonneg hs ha]

theorem large_bad (s Q P D : ℝ) (hp : s*Q ≤ P) (hd : P ≤ D) :
    4*s*Q ≤ 4*D := by linarith

/-- The exceptional valuation costs p³ before the support and rank savings.
Here r,k,v are logarithms of R_*, K and V. -/
theorem rank_support (r k v : ℝ) (hr : 0 ≤ r) (hk : 0 ≤ k) (hv : 2*r ≤ v) :
    3*r + 4*(min v k-v) - 8*min r k ≤ 0 := by
  rcases le_total r k with h | h
  · rw [min_eq_left h]
    linarith [min_le_left v k]
  · rw [min_eq_right h]
    linarith [min_le_right v k]

theorem critical_scale (k : ℝ) :
    (4*k-2*(2*k) = 0) ∧ (4*k-4*k = 0) ∧
    (2*k+(2*k+6*k)/2-6*k+(-(2*k))/16 = -k/8) := by
  refine ⟨by ring, by ring, by ring⟩

/-- Contribution of one repeated coordinate before normalization. -/
theorem repeated_row {ι : Type*} (I : Finset ι) (f : ι → ℝ) :
    (∑ y ∈ I, ∑ z ∈ I, f y * f z * f y * f z) = (∑ y ∈ I, f y^2)^2 := by
  rw [sq, sum_mul]
  refine sum_congr rfl fun y _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun z _ => by ring

/-- Count a repeated row or a repeated column exactly once. -/
theorem repeated_union (r c : Prop) [Decidable r] [Decidable c] (v : ℝ) :
    (if r ∨ c then v else 0) = (if r then v else 0) +
      (if c then v else 0) - (if r ∧ c then v else 0) := by
  by_cases hr : r <;> by_cases hc : c <;> simp [hr, hc]

theorem row_center (v : ℝ) (hv : 0 ≤ v) (hb : v ≤ 4) :
    |v^2-1| ≤ 5*|v-1| := by
  rw [show v^2-1 = (v+1)*(v-1) by ring, abs_mul,
    abs_of_nonneg (by linarith : 0 ≤ v+1)]
  exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)

/-- Eighth moment of the centered row average. -/
theorem row_dimensions :
    (12:ℤ)-2*3 = 8-2 ∧ (12:ℤ)-2*4 = 8-4 := by norm_num

theorem thinning (k : ℝ) :
    (4*k-6*k)/8 = -k/4 ∧ (4*k-6*k)/4 = -k/2 ∧
    -k + (4*k-6*k)/8 = -5*k/4 := by
  refine ⟨by ring, by ring, by ring⟩

end BitstringSieve.Mixed.ColumnRatios
