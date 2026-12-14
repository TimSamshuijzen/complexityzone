import Multisets.LocalModel

/-!
# Prime tests supported on a small set or a short interval

These tests can be dense, with arbitrary cancellation between
overlapping translates. Their energy need not be known.
-/

open Filter Topology Finset
open scoped ComplexConjugate Classical

namespace Multisets.PrimeFourier

variable {x η : ℝ} {S : Finset ℕ}

noncomputable def indices (c : S → ℂ) : Finset ℕ :=
  (univ.filter (fun i : S => c i ≠ 0)).image Subtype.val

theorem indices_subset (c : S → ℂ) : indices c ⊆ S := by
  intro m hm
  obtain ⟨i,_,rfl⟩ := mem_image.mp hm
  exact i.property

/-- Only the frequencies used by nonzero coefficients count. -/
theorem primeTest_local (hη : 0 < η) (hη' : η < 1/2) :
    ∀ᶠ x in atTop, ∀ c : roughInterior x η → ℂ,
      9 * Real.log x ^ 10 * (touched x η (indices c)).card ≤ x^2 →
      PrimeTest hη hη' x (1/2) c := by
  filter_upwards [local_model hη hη',eventually_gt_atTop 1] with x he hx
  intro c hc
  obtain ⟨V,hv,hm⟩ := he (indices c) (indices_subset c) hc
  let A := shifts x η
  let D (m : ℕ) := if m ∈ indices c then prediction hη hη' x m else coeff (A * V) m
  have hx0 : 0 < x := by linarith
  have hl := Real.log_pos hx
  have hd : ∀ m ∈ roughInterior x η, ‖coeff (A*V) m - D m‖ ≤ 1/2 * (x / Real.log x^3) := by
    intro m _
    unfold D
    split
    · exact hm m ‹_›
    · rw [sub_self,norm_zero]; positivity
  have hh := discrepancy_of_model hv hd c
  rw [primeTest_iff]
  unfold ScalarBound
  have eq (i : roughInterior x η) : conj (c i) *
      (coeff (A * products (primeBump hη hη') x) i.val - prediction hη hη' x i.val) =
      conj (c i) * (coeff (A * products (primeBump hη hη') x) i.val - D i.val) := by
    by_cases h : c i = 0
    · simp [h]
    have hi : i.val ∈ indices c := mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
    simp only [D,if_pos hi]
  refine le_trans (le_of_eq (congrArg norm (sum_congr rfl fun i _ => eq i))) (hh.trans ?_)
  exact add_le_add (le_add_of_nonneg_left
    (mul_nonneg (by positivity) (minorCost_nonneg _ _))) le_rfl

/-- The support need not be separated or have compatible phases. -/
theorem primeTest_small_support (hη : 0 < η) (hη' : η < 1/2) :
    ∀ᶠ x in atTop, ∀ c : roughInterior x η → ℂ,
      18 * Real.log x ^ 9 * (indices c).card ≤ x → PrimeTest hη hη' x (1/2) c := by
  filter_upwards [primeTest_local hη hη',prime_card_bound,eventually_gt_atTop 1] with x he hp hx
  intro c hc
  have hx0 : 0 < x := by linarith
  have hl := Real.log_pos hx
  have ha : ((active x η).card:ℝ) * Real.log x ≤ 2*x :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_le _ _)) hl.le).trans hp
  have ht : (touched x η (indices c)).card ≤ (indices c).card * (active x η).card :=
    card_image_le.trans (card_product _ _).le
  apply he c
  refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ht) (by positivity :
    0 ≤ 9 * Real.log x ^ 10)).trans ?_
  rw [Nat.cast_mul]
  have h := mul_le_mul hc ha (by positivity) hx0.le
  linarith

private theorem touched_interval (hx : 0 < x) (c : S → ℂ) {b r : ℕ}
    (hi : ∀ i, c i ≠ 0 → b ≤ i.val ∧ i.val < b+r) :
    ((touched x η (indices c)).card:ℝ) ≤ (r:ℝ) + 2*x := by
  have ht : touched x η (indices c) ⊆ Ico (b-2*⌊x⌋₊) (b+r) := by
    intro n hn
    obtain ⟨⟨m,a⟩,h,rfl⟩ := mem_image.mp hn
    obtain ⟨hm,ha⟩ := mem_product.mp h
    obtain ⟨i,hu,he⟩ := mem_image.mp hm
    have hi' := hi i (mem_filter.mp hu).2
    have ha' := Nat.le_floor ((mem_primesTo hx.le).mp (mem_filter.mp ha).1).2
    change i.val = m at he
    rw [mem_Ico]
    change b-2*⌊x⌋₊ ≤ m-2*a ∧ m-2*a < b+r
    omega
  have h := card_le_card ht
  rw [Nat.card_Ico] at h
  have hu : (touched x η (indices c)).card ≤ r + 2*⌊x⌋₊ := by omega
  refine (Nat.cast_le.mpr hu).trans ?_
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  gcongr
  exact Nat.floor_le hx.le

/-- Every translate of a short interval works, even when every rough
index in it has a nonzero coefficient. -/
theorem primeTest_interval (hη : 0 < η) (hη' : η < 1/2) :
    ∀ᶠ x in atTop, ∀ (c : roughInterior x η → ℂ) (b r : ℕ),
      (∀ i, c i ≠ 0 → b ≤ i.val ∧ i.val < b+r) →
      18 * Real.log x ^ 10 * r ≤ x^2 → PrimeTest hη hη' x (1/2) c := by
  filter_upwards [primeTest_local hη hη',eventually_gt_atTop 1,
    (logPower_limit 10 (by norm_num : (0:ℝ) < 1)).eventually_lt_const
      (by norm_num : (0:ℝ) < 1/36)] with x he hx hl
  intro c b r hi hr
  have hx0 : 0 < x := by linarith
  rw [Real.rpow_one,div_lt_div_iff₀ hx0 (by norm_num)] at hl
  apply he c
  refine (mul_le_mul_of_nonneg_left (touched_interval hx0 c hi)
    (by positivity : 0 ≤ 9 * Real.log x ^ 10)).trans ?_
  linarith [mul_le_mul_of_nonneg_right hl.le hx0.le]

end Multisets.PrimeFourier
