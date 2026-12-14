import Multisets.RamanujanModel

/-!
# Quantitative and qualitative forms of the model estimate

The finite result has a uniform constant for all Q with Q² ≤ x.
A growing cutoff gives an unconditional o(x) coefficient error.
For the smaller x/(2 log³ x) tolerance we specify exactly which
progression estimate remains to be proved.
-/

open Filter Topology Finset

namespace Multisets.PrimeFourier

variable {η : ℝ}

/-- The normalized error is O(1/√Q) once the individual progression
errors are at most Q⁻³. The constant is independent of Q and m. -/
theorem ramanujan_uniform (hη : 0 < η) (hη' : η < 1/2) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ x in atTop,
      ∀ Q : ℕ, 2 ≤ Q → (Q:ℝ)^2 ≤ x →
      IntervalUniform (η/4) (η/2) x Q (1 / (Q:ℝ)^3) →
      ∀ m ∈ roughInterior x η,
        ‖coeff (shifts x η * ramanujanModel x Q (productProfile hη hη')) m -
          prediction hη hη' x m‖ ≤ K * x / Real.sqrt Q := by
  obtain ⟨C,D,hC,hD,h⟩ := ramanujan_error hη hη'
  have hb : 0 < seriesBound := by unfold seriesBound; positivity
  refine ⟨1 + 8*C + (2 + η/4*seriesBound)*D,by positivity,?_⟩
  filter_upwards [h,eventually_gt_atTop 0,eventually_gt_atTop (1/η^2)] with x he hx hg
  intro Q hQ hq hu m hm
  have hp : (2:ℝ) ≤ Q := by exact_mod_cast hQ
  have hp0 : 0 < (Q:ℝ) := by linarith
  have hs : Real.sqrt Q ≤ Q := Real.sqrt_le_iff.mpr ⟨hp0.le,by nlinarith⟩
  have hs0 : 0 < Real.sqrt Q := by positivity
  have hsmall : (Q:ℝ) < η*x := by
    rw [div_lt_iff₀ (by positivity)] at hg
    by_contra! hle
    nlinarith [mul_lt_mul_of_pos_right hg hx,
      pow_le_pow_left₀ (by positivity : 0 ≤ η*x) hle 2]
  refine (he Q _ hQ hsmall (by positivity) hu m hm).trans ?_
  rw [le_div_iff₀ hs0]
  have h₁ : (Q:ℝ) * Real.sqrt Q ≤ x :=
    (mul_le_mul_of_nonneg_left hs hp0.le).trans (by rwa [← sq])
  have h₂ : (2 * (Q:ℝ)^2 * (1 / (Q:ℝ)^3) + η/4 * (seriesBound / Real.sqrt Q)) *
      Real.sqrt Q ≤ 2 + η/4 * seriesBound := by
    rw [add_mul,mul_assoc (η/4),div_mul_cancel₀ _ hs0.ne']
    apply add_le_add_right
    field_simp
    rw [div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hs (sq_nonneg (Q:ℝ))]
  linarith [mul_le_mul_of_nonneg_left h₁ hC,
    mul_le_mul_of_nonneg_left h₂ (mul_nonneg hx.le hD)]

private theorem log_pow_small (d : ℕ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, Real.log x ^ d < c * x := by
  filter_upwards [(logPower_limit d (by norm_num : (0:ℝ) < 1)).eventually_lt_const hc,
    eventually_gt_atTop 0] with x h hx
  rw [Real.rpow_one] at h
  exact (div_lt_iff₀ hx).mp h

/-- This limit uses only the proved prime number theorem in fixed
progressions. The cutoff can depend on η but not on the target m. -/
theorem ramanujan_growing (hη : 0 < η) (hη' : η < 1/2) :
    ∃ Q : ℝ → ℕ, Tendsto Q atTop atTop ∧ ∀ ε : ℝ, 0 < ε →
      ∀ᶠ x in atTop, ∀ m ∈ roughInterior x η,
        ‖coeff (shifts x η * ramanujanModel x (Q x) (productProfile hη hη')) m -
          prediction hη hη' x m‖ ≤ ε*x := by
  obtain ⟨R,hR,hu⟩ := intervalUniform_growing (by positivity : 0 < η/4)
    (by linarith : η/4 < η/2)
  let Q (x : ℝ) := min (R x) ⌊Real.log x⌋₊
  have ht : Tendsto Q atTop atTop := by
    apply tendsto_atTop.2
    intro n
    filter_upwards [hR.eventually (eventually_ge_atTop n),
      (tendsto_nat_floor_atTop.comp Real.tendsto_log_atTop).eventually
        (eventually_ge_atTop n)] with x hr hl
    exact le_min hr hl
  obtain ⟨K,hK,he⟩ := ramanujan_uniform hη hη'
  refine ⟨Q,ht,fun ε hε => ?_⟩
  filter_upwards [he,hu 3,ht.eventually (eventually_ge_atTop 2),
    (tendsto_natCast_atTop_atTop.comp ht).eventually (eventually_ge_atTop ((K/ε)^2)),
    log_pow_small 2 (by norm_num : (0:ℝ) < 1),eventually_gt_atTop 1]
    with x h hI hQ hg hl hx
  intro m hm
  have hq : Q x ≤ R x := min_le_left _ _
  have hx0 : 0 < x := by linarith
  have hp : 0 < (Q x : ℝ) := Nat.cast_pos.mpr (by omega)
  have hc : (Q x : ℝ) ≤ Real.log x :=
    (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (Real.log_pos hx).le)
  have hs : (Q x : ℝ)^2 ≤ x := (pow_le_pow_left₀ hp.le hc 2).trans (by linarith)
  have hI' : IntervalUniform (η/4) (η/2) x (Q x) (1/(Q x:ℝ)^3) := by
    intro k hk a
    refine (hI k (mem_range.mpr ((mem_range.mp hk).trans_le hq)) a).trans_le ?_
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hp.le (by exact_mod_cast hq) 3)
  refine (h _ hQ hs hI' m hm).trans ?_
  have hsq : K/ε ≤ Real.sqrt (Q x) := by
    simpa only [Real.sqrt_sq (by positivity : 0 ≤ K/ε)] using Real.sqrt_le_sqrt hg
  rw [div_le_iff₀ (by positivity)]
  rw [div_le_iff₀ hε] at hsq
  linarith [mul_le_mul_of_nonneg_right hsq hx0.le]

/-- Any Q in this range is large enough for the coefficient part
of the prime test. The uniform progression estimate is explicit. -/
theorem ramanujan_log (hη : 0 < η) (hη' : η < 1/2) :
    ∀ᶠ x in atTop, ∀ Q : ℕ, Real.log x ^ 8 ≤ Q → (Q:ℝ)^2 ≤ x →
      IntervalUniform (η/4) (η/2) x Q (1 / (Q:ℝ)^3) →
      ∀ m ∈ roughInterior x η,
        ‖coeff (shifts x η * ramanujanModel x Q (productProfile hη hη')) m -
          prediction hη hη' x m‖ ≤ 1/2 * (x / Real.log x ^ 3) := by
  obtain ⟨K,hK,he⟩ := ramanujan_uniform hη hη'
  filter_upwards [he,Real.tendsto_log_atTop.eventually (eventually_ge_atTop (2*K+2)),
    eventually_gt_atTop 1] with x h hl hx
  intro Q hQ hs hu m hm
  have hx0 : 0 < x := by linarith
  have hlog := Real.log_pos hx
  have h2 : (2:ℝ) ≤ Q := by
    refine le_trans ?_ hQ
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (by linarith : 2 ≤ Real.log x) 8
    linarith
  refine (h Q (by exact_mod_cast h2) hs hu m hm).trans ?_
  have hsq : Real.log x ^ 4 ≤ Real.sqrt Q := by
    rw [show 8 = 4*2 by rfl,pow_mul] at hQ
    simpa only [Real.sqrt_sq (by positivity : 0 ≤ Real.log x ^ 4)] using Real.sqrt_le_sqrt hQ
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hsq).trans ?_
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [mul_le_mul_of_nonneg_left (show 2*K ≤ Real.log x by linarith)
    (by positivity : 0 ≤ x * Real.log x ^ 3)]

end Multisets.PrimeFourier
