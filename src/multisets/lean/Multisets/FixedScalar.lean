import Multisets.FixedDual
import Multisets.MinorPhase

/-!
# Testing the fixed estimate on the actual prime counts

Both unknown functions disappear. The scalar bound with the original
constants is necessary. A strict saving in the last constant suffices.
-/

open Filter Topology Finset AddCircle MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace Multisets.PrimeFourier

variable {A B W : Signal} {U R T t x η : ℝ} {S : Finset ℕ} {D : ℕ → ℂ}

private theorem pairing (W A B : Signal) (c : S → ℂ) :
    (∑ i : S, conj (c i) * coeff (W*A*B) i.val) =
      ∫ z, W z * A z * (B * star (poly S c)) z ∂haarAddCircle := by
  have he : (∑ i : S, conj (c i) * coeff (W*A*B) i.val) =
      ⟪asL2 (poly S c),asL2 (W*A*B)⟫_ℂ := by
    simp only [poly,map_sum,map_smul,sum_inner,inner_smul_left,coeff]
  rw [he]
  unfold asL2
  rw [MeasureTheory.ContinuousMap.inner_toLp]
  congr 1
  funext z
  simp only [ContinuousMap.mul_apply,ContinuousMap.star_apply,Complex.star_def,mul_assoc]

/-- A single scalar inequality for a test polynomial. The minor cost
vanishes on the zero set of A. -/
def ScalarBound (A B : Signal) (D : ℕ → ℂ) (U R T : ℝ) (c : S → ℂ) : Prop :=
  ‖∑ i : S, conj (c i) * (coeff (A*B) i.val - D i.val)‖ ≤
    U * minorCost A (B * star (poly S c)) + R * ‖asL2 (star A * poly S c)‖ +
      T * ∑ i : S, ‖c i‖

theorem scalar_necessary_at {χ : Signal} (hu : ‖A - χ*A‖ ≤ U)
    (c : S → ℂ)
    (h : ‖∑ i : S, conj (c i) * (coeff (A*(χ*B)) i.val - D i.val)‖ ≤
      R * ‖asL2 (star A * poly S c)‖ + T * ∑ i : S, ‖c i‖) :
    ScalarBound A B D U R T c := by
  have hw : ‖(1-χ)*A‖ ≤ U := by rwa [sub_mul,one_mul]
  have he : (∑ i : S, conj (c i) * (coeff (A*B) i.val - D i.val)) =
      (∑ i : S, conj (c i) * coeff ((1-χ)*A*B) i.val) +
      (∑ i : S, conj (c i) * (coeff (A*(χ*B)) i.val - D i.val)) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [show (1-χ)*A*B = A*B - A*(χ*B) by ring,coeff,coeff,coeff,map_sub,inner_sub_right]
    ring
  unfold ScalarBound
  rw [he,pairing,add_assoc]
  exact (norm_add_le _ _).trans (add_le_add (minor_upper hw _) h)

theorem scalar_necessary {χ : Signal} (hu : ‖A - χ*A‖ ≤ U)
    (h : DiscrepancyBound A (χ*B) S D R T) (c : S → ℂ) :
    ScalarBound A B D U R T c :=
  scalar_necessary_at hu c (h c)

theorem scalar_sufficient (hu : 0 ≤ U) (hr : 0 ≤ R) (ht : 0 ≤ t) (hlt : t < T)
    (h : ∀ c : S → ℂ, ScalarBound A B D U R t c) :
    ∃ χ : Signal, ‖A - χ*A‖ ≤ U ∧ DiscrepancyBound A (χ*B) S D R T := by
  have hm : t < (t+T)/2 := by linarith
  apply simultaneous_cutoff hr (ht.trans hm.le) (show (t+T)/2 < T by linarith)
  intro c
  by_cases hc : c = 0
  · subst c
    exact ⟨0,by simpa using hu,by simp; positivity⟩
  have hp : 0 < ∑ i : S, ‖c i‖ := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hc
    exact sum_pos' (fun _ _ => norm_nonneg _) ⟨i,mem_univ i,norm_pos_iff.mpr hi⟩
  let Z := ∑ i : S, conj (c i) * (coeff (A*B) i.val - D i.val)
  have he : Z.re ≤ U * minorCost A (B * star (poly S c)) +
      R * ‖asL2 (star A * poly S c)‖ + t * ∑ i : S, ‖c i‖ :=
    (Complex.re_le_norm _).trans (h c)
  have hs : Z.re - (R * ‖asL2 (star A * poly S c)‖ + (t+T)/2 * ∑ i : S, ‖c i‖) <
      U * minorCost A (B * star (poly S c)) := by
    linarith [mul_lt_mul_of_pos_right hm hp]
  obtain ⟨W,hw,hh⟩ := minor_attainment _ _ hu hs
  refine ⟨W,hw,?_⟩
  rw [show (∑ i : S, conj (c i) * (coeff (A*B) i.val - D i.val - coeff (W*A*B) i.val)) =
      Z - ∑ i : S, conj (c i) * coeff (W*A*B) i.val by
        unfold Z; simp only [mul_sub,sum_sub_distrib],pairing,Complex.sub_re]
  linarith

/-- The arithmetic inequality with no unknown cutoff or model. Only
the tolerance multiplier b on the last term is left adjustable. -/
def PrimeTest (hη : 0 < η) (hη' : η < 1/2) (x b : ℝ) (c : roughInterior x η → ℂ) : Prop :=
  let w : ℝ → ℝ := primeBump hη hη'
  let P := poly (roughInterior x η) c
  ‖∑ i : roughInterior x η, conj (c i) *
      (↑(fixedMass w x η i.val) - prediction hη hη' x i.val)‖ ≤
    x / Real.log x ^ 4 * minorCost (shifts x η) (products w x * star P) +
    x / Real.log x ^ 3 * ‖asL2 (star (shifts x η) * P)‖ +
    (b * (x / Real.log x ^ 3)) * ∑ i : roughInterior x η, ‖c i‖

theorem primeTest_iff (hη : 0 < η) (hη' : η < 1/2) (x b : ℝ)
    (c : roughInterior x η → ℂ) :
    PrimeTest hη hη' x b c ↔ ScalarBound (shifts x η) (products (primeBump hη hη') x)
      (prediction hη hη' x) (x / Real.log x ^ 4) (x / Real.log x ^ 3)
      (b * (x / Real.log x ^ 3)) c := by
  simp only [PrimeTest,ScalarBound,fixedMass_eq]

theorem primeTest_of_fixedArcBounds (h : FixedArcBounds) (hη : 0 < η) (hη' : η < 1/2) :
    ∀ᶠ x in atTop, ∀ c, PrimeTest hη hη' x 1 c := by
  filter_upwards [fixedArcBounds_iff.mp h η hη hη'] with x he
  obtain ⟨χ,hχ,hd⟩ := he
  intro c
  rw [primeTest_iff,one_mul]
  exact scalar_necessary hχ hd c

theorem fixedArcBounds_of_primeTest {b : ℝ} (hb : 0 ≤ b) (hb' : b < 1)
    (h : ∀ (η : ℝ) (hη : 0 < η) (hη' : η < 1/2), ∀ᶠ x in atTop, ∀ c,
      PrimeTest hη hη' x b c) : FixedArcBounds := by
  rw [fixedArcBounds_iff]
  intro η hη hη'
  filter_upwards [h η hη hη',eventually_gt_atTop 1] with x he hx
  have hx0 : 0 < x := by linarith
  have hl := Real.log_pos hx
  have hr : 0 < x / Real.log x ^ 3 := by positivity
  exact scalar_sufficient (by positivity) hr.le (mul_nonneg hb hr.le)
    (mul_lt_of_lt_one_left hr hb') (fun c => (primeTest_iff _ _ _ _ c).mp (he c))

end Multisets.PrimeFourier
