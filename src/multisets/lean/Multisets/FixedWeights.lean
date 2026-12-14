import Multisets.FixedDual
import Multisets.PrimeIntervals

/-!
# Size of the shift polynomial and of the individual discrepancies

These estimates are uniform in the coefficient index. The lower bound
for the shift energy uses only the ordinary prime number theorem.
-/

open Filter Topology Finset AddCircle MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace Multisets.PrimeFourier

variable {x η : ℝ} {w : ℝ → ℝ}

noncomputable def active (x η : ℝ) :=
  (primesTo x).filter (fun a : ℕ => η*x/4 < (a:ℝ) ∧ (a:ℝ) ≤ η*x/2)

theorem shifts_active (x η : ℝ) :
    shifts x η = ∑ a ∈ active x η, tone (Real.log a) (2*a) := by
  rw [active,sum_filter,shifts]

theorem active_mass (hη : 0 < η) (hη' : η < 1/2) :
    Tendsto (fun x : ℝ => (∑ a ∈ active x η, Real.log a) / x) atTop (𝓝 (η/4)) := by
  have he := intervalMass_limit (a := (1 : ZMod 1)) isUnit_one
    (by positivity : 0 < η/4) (by linarith : η/4 < η/2)
  rw [Nat.totient_one,Nat.cast_one,div_one,show η/2-η/4 = η/4 by ring] at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  have h (y : ℝ) : classPrimes (1 : ZMod 1) y = primesTo y :=
    filter_true_of_mem (fun _ _ => Subsingleton.elim _ _)
  rw [intervalMass,h,h]
  have hs : primesTo (η/2*x) \ primesTo (η/4*x) = active x η := by
    ext a
    rw [active,mem_filter,mem_sdiff,mem_primesTo (by positivity),mem_primesTo (by positivity),
      mem_primesTo hx.le]
    have hu : η/2*x ≤ x := mul_le_of_le_one_left hx.le (by linarith)
    constructor
    · rintro ⟨⟨ha,hb⟩,hc⟩
      have hh := lt_of_not_ge (fun h => hc ⟨ha,h⟩)
      exact ⟨⟨ha,hb.trans hu⟩,by linarith,by linarith⟩
    · rintro ⟨⟨ha,_⟩,hb,hc⟩
      exact ⟨⟨ha,by linarith⟩,fun h => by linarith [h.2]⟩
  rw [hs]

/-- A lower bound of order x log x for a fixed η. -/
theorem shifts_energy_lower (hη : 0 < η) (hη' : η < 1/2) :
    ∀ᶠ x in atTop, η/16*x*Real.log x ≤ ‖asL2 (shifts x η)‖^2 := by
  have hm := (active_mass hη hη').eventually_const_lt (show η/8 < η/4 by linarith)
  filter_upwards [hm,eventually_gt_atTop 1,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (-2*Real.log (η/4)))]
    with x h hx hl
  have hx0 : 0 < x := by linarith
  have hlog := Real.log_pos hx
  rw [lt_div_iff₀ hx0] at h
  rw [shifts_energy_eq,← sum_filter]
  calc
    _ = η/8*x * (Real.log x/2) := by ring
    _ ≤ (∑ a ∈ active x η, Real.log a) * (Real.log x/2) :=
      mul_le_mul_of_nonneg_right h.le (by positivity)
    _ ≤ _ := by
      rw [sum_mul]
      apply sum_le_sum
      intro a ha
      have hh := (mem_filter.mp ha).2.1
      rw [show η*x/4 = η/4*x by ring] at hh
      have he := Real.log_le_log (by positivity) hh.le
      rw [Real.log_mul (by positivity) hx0.ne'] at he
      rw [sq]
      exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)

theorem coeff_shift (a m : ℕ) (w : ℝ → ℝ) (x : ℝ) :
    coeff (tone (Real.log a) (2*a) * products w x) m =
      if 2*a ≤ m then (Real.log a : ℂ) * coeff (products w x) (m-2*a) else 0 := by
  rw [products,mul_sum,coeff_sum,coeff_sum]
  split
  · rename_i h
    rw [mul_sum]
    apply sum_congr rfl
    intro p _
    rw [tone_mul,coeff_tone,coeff_tone,Complex.ofReal_mul]
    by_cases he : m = 2*a + p.1*p.2
    · rw [if_pos he,if_pos (show m-2*a = p.1*p.2 by omega)]
    · rw [if_neg he,if_neg (show m-2*a ≠ p.1*p.2 by omega),mul_zero]
  · rename_i h
    apply sum_eq_zero
    intro p _
    rw [tone_mul,coeff_tone,if_neg (by omega)]

theorem fixed_coeff_bound (hx : 1 < x) (hp : ((primesTo x).card:ℝ) * Real.log x ≤ 2*x)
    (hw : ∀ t, |w t| ≤ 1) (η : ℝ) (m : ℕ) :
    ‖coeff (shifts x η * products w x) m‖ ≤ 4*x * Real.log x^2 := by
  have hx0 : 0 < x := by linarith
  have hl := Real.log_pos hx
  rw [shifts_active,sum_mul,coeff_sum]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _
    (Real.log x * (2 * Real.log x^2)) ?_).trans ?_)
  · intro a ha
    obtain ⟨pa,hu⟩ := (mem_primesTo hx0.le).mp (mem_filter.mp ha).1
    rw [coeff_shift]
    split
    · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (Real.log_nonneg (by exact_mod_cast pa.one_lt.le))]
      exact mul_le_mul (Real.log_le_log (Nat.cast_pos.mpr pa.pos) hu)
        (products_coeff_bound hx hw _) (norm_nonneg _) hl.le
    · rw [norm_zero]; positivity
  have hc : ((active x η).card:ℝ) * Real.log x ≤ 2*x :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_le _ _)) hl.le).trans hp
  rw [nsmul_eq_mul,← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans (le_of_eq (by ring))

private theorem profile_bounded (hη : 0 < η) (hη' : η < 1/2) (y : ℝ) :
    ‖productProfile hη hη' y‖ ≤ (1/(η/4)) * volume.real (Set.Icc (η/4) (1-η/4)) := by
  let w := primeBump hη hη'
  refine norm_setIntegral_le_of_norm_le_const measure_Icc_lt_top ?_
  intro v hv
  have hv0 : 0 < v := lt_of_lt_of_le (by positivity) hv.1
  change ‖w v * w (y/v) / v‖ ≤ _
  rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (mul_nonneg w.nonneg w.nonneg) hv0.le)]
  exact (div_le_div_of_nonneg_right (mul_le_one₀ w.le_one w.nonneg w.le_one) hv0.le).trans
    (one_div_le_one_div_of_le (by positivity) hv.1)

theorem discrepancy_uniform (hη : 0 < η) (hη' : η < 1/2) :
    ∀ᶠ x : ℝ in atTop, ∀ m : ℕ,
      ‖coeff (shifts x η * products (primeBump hη hη') x) m - prediction hη hη' x m‖
        ≤ 5*x * Real.log x^2 := by
  let C := ‖η/4 * singularConstant‖ *
    ((1/(η/4)) * volume.real (Set.Icc (η/4) (1-η/4)))
  filter_upwards [prime_card_bound,eventually_gt_atTop 1,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (C+1))] with x hp hx hl
  intro m
  have hx0 : 0 < x := by linarith
  have hw (v) : |primeBump hη hη' v| ≤ 1 := by
    rw [abs_of_nonneg (primeBump hη hη').nonneg]
    exact (primeBump hη hη').le_one
  have hm : ‖prediction hη hη' x m‖ ≤ x * Real.log x^2 := by
    rw [prediction,Complex.norm_real,norm_mul,Real.norm_eq_abs,abs_of_pos hx0,
      mainTerm,norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ hx0.le
    have hc : C ≤ Real.log x^2 := by nlinarith [sq_nonneg (Real.log x-1)]
    exact (mul_le_mul_of_nonneg_left (profile_bounded hη hη' _) (norm_nonneg _)).trans hc
  exact (norm_sub_le _ _).trans ((add_le_add (fixed_coeff_bound hx hp hw η m) hm).trans
    (le_of_eq (by ring)))

end Multisets.PrimeFourier
