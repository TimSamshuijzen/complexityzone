import BitstringSieve.MixedEvenRatios

/-!
Finite steps of DENOMINATOR_TWISTS.md. The complete moment, divisor estimates,
and passage to growing boxes are outside Lean.
-/
open Finset
namespace BitstringSieve.Mixed.DenominatorTwists

/-- Reciprocal changes of the two denominators keep their product fixed. -/
theorem reciprocal {F : Type*} [Field F] (c d e a : F)
    (hd : d ≠ 0) (he : e ≠ 0) (ha : a ≠ 0) :
    (a*d)*(e/a) = d*e ∧
    -c/((a*d)^2*(e/a)) = (-c/(d^2*e))/a ∧
    c/((a*d)*(e/a)^2) = a*(c/(d*e^2)) := by
  constructor
  · field_simp
    ring
  constructor <;> field_simp <;> ring

/-- The product and ratio recover the cube and direction of the denominators. -/
theorem invariants {F : Type*} [Field F] (c d e a r : F)
    (hc : c ≠ 0) (hd : d ≠ 0) (he : e ≠ 0) (ha : a ≠ 0) (hr : r ≠ 0) :
    let u := r*(-c/(d^2*e))/a
    let v := r*a*(c/(d*e^2))
    u*v*(d*e)^3 = -(r*c)^2 ∧ v/u = -(a^2*d)/e := by
  dsimp only
  constructor
  · simp only [neg_div, mul_neg, neg_mul, neg_inj]
    calc
      _ = (r*c)^2*((a⁻¹*a)*(d⁻¹*d)^3*(e⁻¹*e)^3) := by
        simp only [div_eq_mul_inv, mul_inv_rev, inv_pow]
        ring
      _ = _ := by rw [inv_mul_cancel₀ ha, inv_mul_cancel₀ hd, inv_mul_cancel₀ he]; ring
  · field_simp
    ring

/-- Change from the two input frequencies to the two output frequencies. -/
theorem frequencies {G : Type*} [CommGroup G] (k l r a : G)
    (f g : G →* ℂ) :
    f (r*k/a)*g (r*a*l) =
      (f k*g l)*((f r*g r)*(g a/f a)) := by
  rw [map_div, map_mul, map_mul, map_mul]
  ring

/-- Averaging any nonnegative kernel against a bounded-multiplicity map. -/
theorem fibre_bound {ι κ : Type*} [DecidableEq κ] (I : Finset ι) (D : Finset κ)
    (f : ι → κ) (w : κ → ℝ) (M : ℕ)
    (hf : ∀ i ∈ I, f i ∈ D) (hw : ∀ d ∈ D, 0 ≤ w d)
    (hm : ∀ d ∈ D, (I.filter fun i => f i = d).card ≤ M) :
    (∑ i ∈ I, w (f i)) ≤ M*∑ d ∈ D, w d :=
  ConstantDirection.lift_sum I D f w M hf hw hm

/-- A whole interval of gap ratios at one denominator character.
All group-order normalization factors are outside the inequality. -/
theorem column {ι κ δ : Type*} (I : Finset ι) (A : Finset κ) (J : Finset δ)
    (w : ι → κ → ℂ) (E : δ → ι → ℂ) (D : κ → ℂ) (M : ℝ)
    (hd : ∀ a ∈ A, ‖D a‖ = 1) (hm : ∀ i ∈ I, ∑ a ∈ A, ‖w i a‖ ≤ M) :
    ‖∑ k ∈ J, ∑ i ∈ I, ∑ a ∈ A, w i a * D a * E k i‖ ≤
      M * ∑ i ∈ I, ‖∑ k ∈ J, E k i‖ := by
  rw [sum_comm, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
  rw [sum_comm]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (hm i hi) (norm_nonneg _))
  rw [sum_mul]
  refine sum_le_sum fun a ha => ?_
  rw [← mul_sum, norm_mul, norm_mul, hd a ha, mul_one]

/-- Cost of a positive triangular weight, given a bound for each row sum. -/
theorem weighted_mean {ι κ : Type*} (I : Finset ι) (A : Finset κ)
    (w : ι → κ → ℝ) (f : ι → ℝ) (M : ℝ)
    (hf : ∀ i ∈ I, 0 ≤ f i) (hm : ∀ i ∈ I, ∑ a ∈ A, w i a ≤ M) :
    (∑ a ∈ A, ∑ i ∈ I, f i*w i a) ≤ (∑ i ∈ I, f i)*M :=
  EvenRatios.mean_cost A I f (fun a i => w i a) M hf hm

/-- Orthogonality on products gives the fourth moment of the multiplier.
The indices x,y stand for ordered pairs of denominator pairs. -/
theorem product_energy {ι κ : Type*} (D : Finset ι) (A : Finset κ)
    (C : κ → ι → ℂ) (M : κ → ℂ) (W : ι → ι → ℂ)
    (hs : ∀ k ∈ A, M k ^ 2 = ∑ x ∈ D, C k x)
    (ho : ∀ x ∈ D, ∀ y ∈ D, (∑ k ∈ A, C k x * star (C k y)) = W x y) :
    (∑ k ∈ A, M k ^ 2 * star (M k ^ 2)) = ∑ x ∈ D, ∑ y ∈ D, W x y := by
  calc
    _ = ∑ k ∈ A, (∑ x ∈ D, C k x) * star (∑ y ∈ D, C k y) := by
      refine sum_congr rfl fun k hk => ?_
      rw [hs k hk]
    _ = _ := by
      simp only [star_sum, sum_mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun x hx => ?_
      rw [sum_comm]
      exact sum_congr rfl (ho x hx)

/-- Two lifts for a joint frequency. -/
theorem two_lifts (x y : ℂ) :
    ‖x+y‖^4 ≤ 8*(‖x‖^4+‖y‖^4) := by
  have h := norm_add_le x y
  have h' : (‖x‖ + ‖y‖)^2 ≤ 2*(‖x‖^2+‖y‖^2) := by
    nlinarith [sq_nonneg (‖x‖-‖y‖)]
  calc
    _ ≤ (‖x‖ + ‖y‖)^4 := by gcongr
    _ = ((‖x‖ + ‖y‖)^2)^2 := by ring
    _ ≤ (2*(‖x‖^2+‖y‖^2))^2 := by gcongr
    _ ≤ _ := by nlinarith [sq_nonneg (‖x‖^2-‖y‖^2)]

/-- Any data-dependent subset of the joint frequency plane. -/
theorem sparse {ι : Type*} (D J : Finset ι) (w : ι → ℂ) (hj : J ⊆ D) :
    (∑ i ∈ J, ‖w i‖)^4 ≤ (J.card : ℝ)^3 * ∑ i ∈ D, ‖w i‖^4 := by
  have h : (∑ i ∈ J, ‖w i‖)^2 ≤ (J.card : ℝ) * ∑ i ∈ J, ‖w i‖^2 :=
    sq_sum_le_card_mul_sum_sq ..
  have k : (∑ i ∈ J, ‖w i‖^2)^2 ≤ (J.card : ℝ) * ∑ i ∈ J, (‖w i‖^2)^2 :=
    sq_sum_le_card_mul_sum_sq ..
  simp only [← pow_mul, show 2*2 = (4:ℕ) by decide] at k
  calc
    _ = ((∑ i ∈ J, ‖w i‖)^2)^2 := by ring
    _ ≤ ((J.card : ℝ) * ∑ i ∈ J, ‖w i‖^2)^2 := by gcongr
    _ = (J.card : ℝ)^2 * (∑ i ∈ J, ‖w i‖^2)^2 := mul_pow _ _ _
    _ ≤ (J.card : ℝ)^2 * ((J.card : ℝ) * ∑ i ∈ J, ‖w i‖^4) := by gcongr
    _ = (J.card : ℝ)^3 * ∑ i ∈ J, ‖w i‖^4 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hj
      (fun _ _ _ => by positivity)) (by positivity)

theorem exponents :
    (8:ℚ)/5 * (3/4) - 6/5 = 0 ∧
    (1:ℚ) - 6/5 = -1/5 ∧
    (4:ℚ) - 6/5 = 14/5 := by norm_num

end BitstringSieve.Mixed.DenominatorTwists
