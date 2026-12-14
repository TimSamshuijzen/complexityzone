import Multisets.PrimeFourier
import Multisets.PrimeProgressions
import Multisets.PrimeProfile

/-!
# Passing from spectral bounds to the fixed interval estimate

The three bounds on the cutoff, product approximation and its main
coefficient are separated from the Fourier and counting arguments.
All powers and constants in the mean-square transfer are explicit.
-/

open Filter Topology Finset AddCircle
open scoped InnerProductSpace

namespace Multisets.PrimeFourier

variable {x η : ℝ} {w M : ℝ → ℝ} {χ V : Signal}

theorem shifts_norm (hx : 1 < x) (η : ℝ) :
    ‖shifts x η‖ ≤ (primesTo x).card * Real.log x := by
  have hx0 : 0 < x := by linarith
  have hl := Real.log_pos hx
  unfold shifts
  apply (norm_sum_le _ _).trans
  refine (sum_le_card_nsmul _ _ (Real.log x) ?_).trans ?_
  · intro p hp
    obtain ⟨pp,hle⟩ := (mem_primesTo hx0.le).mp hp
    split
    · unfold tone
      rw [norm_smul (Real.log p : ℂ) (fourier ((2*p:ℕ):ℤ) : Signal),
        fourier_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (Real.log_nonneg (by exact_mod_cast pp.one_lt.le))]
      exact Real.log_le_log (Nat.cast_pos.mpr pp.pos) hle
    · rw [norm_zero]; exact hl.le
  rw [nsmul_eq_mul]

/-- The counting estimate needed for the sharper second moment. -/
theorem prime_card_bound :
    ∀ᶠ x : ℝ in atTop, ((primesTo x).card:ℝ) * Real.log x ≤ 2*x := by
  filter_upwards [prime_count_limit.eventually_lt_const (by norm_num : (1:ℝ) < 2),
    eventually_gt_atTop 0] with x he hx
  exact ((div_lt_iff₀ hx).mp he).le

theorem products_energy_sharp (hx : 1 < x) (hw : ∀ t, |w t| ≤ 1)
    (hp : ((primesTo x).card:ℝ) * Real.log x ≤ 2*x) :
    ‖asL2 (products w x)‖^2 ≤ 8*x^2*Real.log x^2 := by
  have hl := Real.log_pos hx
  refine (products_card_energy hx hw).trans ?_
  calc
    _ = 2 * (((primesTo x).card:ℝ) * Real.log x)^2 * Real.log x^2 := by ring
    _ ≤ 2 * (2*x)^2 * Real.log x^2 := by gcongr
    _ = _ := by ring

/-- Minor arcs. χ is the major-arc cutoff. -/
theorem minor_energy (hx : 1 < x)
    (hp : ((primesTo x).card:ℝ) * Real.log x ≤ 2*x) (hw : ∀ t, |w t| ≤ 1)
    (hu : ‖shifts x η - χ * shifts x η‖ ≤ x / Real.log x ^ 4) (S : Finset ℕ) :
    (∑ m ∈ S, ‖coeff ((shifts x η - χ * shifts x η) * products w x) m‖^2)
      ≤ 8*x^4 / Real.log x ^ 6 := by
  have hl := Real.log_pos hx
  refine (bessel _ _).trans ((l2_product _ _).trans ?_)
  refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hu 2)
    (products_energy_sharp hx hw hp) (sq_nonneg _) (sq_nonneg _)).trans ?_
  exact le_of_eq (by field_simp; ring)

/-- Major arcs. V approximates the cutoff times the product polynomial. -/
theorem major_energy (hx : 1 < x)
    (hp : ((primesTo x).card:ℝ) * Real.log x ≤ 2*x)
    (hv : ‖asL2 (χ * products w x - V)‖^2 ≤ x^2 / Real.log x ^ 6)
    (η : ℝ) (S : Finset ℕ) :
    (∑ m ∈ S, ‖coeff (shifts x η * (χ * products w x - V)) m‖^2)
      ≤ 4*x^4 / Real.log x ^ 6 := by
  have hl := Real.log_pos hx
  refine (bessel _ _).trans ((l2_product _ _).trans ?_)
  refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ((shifts_norm hx η).trans hp) 2)
    hv (sq_nonneg _) (sq_nonneg _)).trans ?_
  exact le_of_eq (by field_simp; ring)

private theorem add_coeff (F G : Signal) (m : ℕ) :
    coeff (F+G) m = coeff F m + coeff G m := by
  rw [coeff,coeff,coeff,map_add,inner_add_right]

private theorem three_sq (a b c : ℂ) :
    ‖a + b + c‖^2 ≤ 3*(‖a‖^2 + ‖b‖^2 + ‖c‖^2) := by
  apply (pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans
    (add_le_add_right (norm_add_le a b) ‖c‖)) 2).trans
  nlinarith [sq_nonneg (‖a‖-‖b‖),sq_nonneg (‖b‖-‖c‖),sq_nonneg (‖a‖-‖c‖)]

private theorem model_energy (hx : 1 < x)
    (hm : ∀ m ∈ roughInterior x η,
      ‖coeff (shifts x η * V) m - ↑(x * M (m / x^2))‖ ≤ x / Real.log x ^ 3) :
    (∑ m ∈ roughInterior x η,
      ‖coeff (shifts x η * V) m - ↑(x * M (m / x^2))‖^2) ≤ 2*x^4 / Real.log x ^ 6 := by
  have hl := Real.log_pos hx
  classical
  have hc : ((roughInterior x η).card:ℝ) ≤ 2*x^2 := by
    have hc : (roughInterior x η).card ≤ ⌊x^2⌋₊+1 :=
      (card_filter_le _ _).trans (card_range _).le
    have hc' := Nat.cast_le (α := ℝ) |>.mpr hc
    rw [Nat.cast_add,Nat.cast_one] at hc'
    nlinarith [Nat.floor_le (sq_nonneg x)]
  refine (sum_le_card_nsmul _ _ ((x / Real.log x ^ 3)^2)
    (fun m h => pow_le_pow_left₀ (norm_nonneg _) (hm m h) _)).trans ?_
  rw [nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hc (sq_nonneg _)).trans (le_of_eq (by field_simp; ring))

/-- The unnormalized sum of squared coefficient errors is at most
42 x⁴ / log⁶ x. This includes the discarded minor arcs. -/
theorem fixed_transfer (hx : 1 < x)
    (hp : ((primesTo x).card:ℝ) * Real.log x ≤ 2*x) (hw : ∀ t, |w t| ≤ 1)
    (hu : ‖shifts x η - χ * shifts x η‖ ≤ x / Real.log x ^ 4)
    (hv : ‖asL2 (χ * products w x - V)‖^2 ≤ x^2 / Real.log x ^ 6)
    (hm : ∀ m ∈ roughInterior x η,
      ‖coeff (shifts x η * V) m - ↑(x * M (m / x^2))‖ ≤ x / Real.log x ^ 3) :
    (∑ m ∈ roughInterior x η, (fixedMass w x η m - x*M (m/x^2))^2)
      ≤ 42*x^4 / Real.log x ^ 6 := by
  let S := roughInterior x η
  let F := (shifts x η - χ * shifts x η) * products w x
  let G := shifts x η * (χ * products w x - V)
  let J := shifts x η * V
  have he : shifts x η * products w x = F + G + J := by unfold F G J; ring
  calc
    _ ≤ ∑ m ∈ S, 3 * (‖coeff F m‖^2 + ‖coeff G m‖^2 +
        ‖coeff J m - ↑(x * M (m / x^2))‖^2) := by
      apply sum_le_sum
      intro m _
      have ht := three_sq (coeff F m) (coeff G m) (coeff J m - ↑(x * M (m / x^2)))
      rw [← add_sub_assoc, ← add_coeff, ← add_coeff, ← he, fixedMass_eq,
        ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs] at ht
      exact ht
    _ ≤ _ := by
      rw [← mul_sum,sum_add_distrib,sum_add_distrib]
      have h := add_le_add (add_le_add (minor_energy hx hp hw hu S)
        (major_energy hx hp hv η S)) (model_energy hx hm)
      refine (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 3)).trans ?_
      exact le_of_eq (by ring)

/-- The normalized prediction from §6, including the length ηx/4. -/
noncomputable def mainTerm (hη : 0 < η) (hη' : η < 1/2) (y : ℝ) :=
  η/4 * singularConstant * productProfile hη hη' y

theorem mainTerm_lower (hη : 0 < η) (hη' : η < 1/2) {y : ℝ}
    (hy : y ∈ Set.Icc (η^2) ((1-η)^2)) :
    η^2/8 ≤ mainTerm hη hη' y := by
  have hs := singular_lower
  have hw := productProfile_lower hη hη' hy
  rw [mainTerm,show η^2/8 = η/4 * 1 * (η/2) by ring]
  gcongr

/-- Three analytic bounds still needed for the fixed route, for the
specific smooth weight and main term proved positive above. -/
def FixedArcBounds : Prop :=
  ∀ (η : ℝ) (hη : 0 < η) (hη' : η < 1/2), ∀ᶠ x : ℝ in atTop, ∃ χ V : Signal,
    ‖shifts x η - χ * shifts x η‖ ≤ x / Real.log x ^ 4 ∧
    ‖asL2 (χ * products (primeBump hη hη') x - V)‖^2 ≤ x^2 / Real.log x ^ 6 ∧
    ∀ m ∈ roughInterior x η,
      ‖coeff (shifts x η * V) m - ↑(x * mainTerm hη hη' (m / x^2))‖ ≤ x / Real.log x ^ 3

theorem fixedInterval_of_arcs (h : FixedArcBounds) : FixedIntervalEstimate := by
  intro η hη hη'
  let w : ℝ → ℝ := primeBump hη hη'
  let M := mainTerm hη hη'
  have hw (t) : |w t| ≤ 1 := by
    rw [abs_of_nonneg (show 0 ≤ w t from (primeBump hη hη').nonneg)]
    exact (primeBump hη hη').le_one
  refine ⟨w,M,η^2/8,by positivity,fun y hy => mainTerm_lower hη hη' hy,?_⟩
  filter_upwards [h η hη hη',prime_card_bound,eventually_gt_atTop 1,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 7)] with x he hp hx hl
  obtain ⟨χ,V,hu,hv,hm⟩ := he
  have hx0 : 0 < x := by linarith
  have hl0 := Real.log_pos hx
  have heq (m : ℕ) : (fixedMass w x η m / x - M (m/x^2))^2 =
      (fixedMass w x η m - x*M (m/x^2))^2 / x^2 := by
    rw [← div_pow, sub_div, mul_div_cancel_left₀ _ hx0.ne']
  simp_rw [heq]
  rw [← sum_div]
  refine (div_le_div_of_nonneg_right (fixed_transfer hx hp hw hu hv hm) (sq_nonneg x)).trans ?_
  have h42 : (42:ℝ) ≤ Real.log x ^ 2 := by nlinarith
  calc
    _ ≤ Real.log x ^ 2 * x^4 / Real.log x ^ 6 / x^2 := by gcongr
    _ = _ := by field_simp; ring

end Multisets.PrimeFourier
