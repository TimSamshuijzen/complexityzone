import Multisets.ProgressionWindows

/-!
# The product estimate from finite real sums

The arithmetic inputs below involve the actual weighted count of
ordered prime factorizations at n, with the explicit periodic main
term subtracted. Only the window estimate is an additional hypothesis
in the deduction of ProductMajor.
-/

open Filter Topology Finset AddCircle MeasureTheory
open scoped Classical

namespace Multisets.PrimeFourier

variable {x η : ℝ} {Q H : ℕ}

noncomputable def productCount (w : ℝ → ℝ) (x : ℝ) (n : ℕ) :=
  ∑ p ∈ primesTo x ×ˢ primesTo x, if n = p.1*p.2 then pairWeight w x p else 0

noncomputable def productError (hη : 0 < η) (hη' : η < 1/2) (x : ℝ) (Q n : ℕ) :=
  productCount (primeBump hη hη') x n - densityWeight Q n * productProfile hη hη' (n/x^2)

theorem productCount_packet (hx : 0 < x) (w : ℝ → ℝ) :
    products w x = packet (productCount w x) (⌊x^2⌋₊+1) := by
  have he (n : ℕ) : tone (productCount w x n) n =
      ∑ p ∈ primesTo x ×ˢ primesTo x,
        tone (if n = p.1*p.2 then pairWeight w x p else 0) n := by
    ext1 t
    simp only [productCount,tone,ContinuousMap.sum_apply,ContinuousMap.smul_apply,
      Complex.ofReal_sum,smul_eq_mul,sum_mul]
  simp only [packet,he,products]
  rw [sum_comm (s := range _)]
  apply sum_congr rfl
  intro p hp
  obtain ⟨hb,hc⟩ := mem_product.mp hp
  have hle : ((p.1*p.2:ℕ):ℝ) ≤ x^2 := by
    rw [Nat.cast_mul,sq]
    exact mul_le_mul ((mem_primesTo hx.le).mp hb).2 ((mem_primesTo hx.le).mp hc).2
      (by positivity) hx.le
  have hm := mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hle))
  rw [sum_eq_single_of_mem (p.1*p.2) hm]
  · rw [if_pos rfl]
  · intro n _ hn
    ext1 t
    simp [hn,tone]

theorem productError_packet (hx : 0 < x) (hη : 0 < η) (hη' : η < 1/2) (Q : ℕ) :
    products (primeBump hη hη') x - ramanujanModel x Q (productProfile hη hη') =
      packet (productError hη hη' x Q) (⌊x^2⌋₊+1) := by
  rw [productCount_packet hx,packet,ramanujanModel,packet,← sum_sub_distrib]
  apply sum_congr rfl
  intro n _
  ext1 t
  simp [productError,tone,smul_eq_mul,sub_mul]

/-- A real, finite sum of squares. Each progression has step 2d.
All endpoints, including those affected by zero extension, are counted. -/
noncomputable def windowSquares (hη : 0 < η) (hη' : η < 1/2) (x : ℝ) (Q H : ℕ) :=
  ∑ d ∈ Icc 1 Q, ∑ n ∈ range (⌊x^2⌋₊+1+2*d*H),
    (progressionSum (productError hη hη' x Q) (⌊x^2⌋₊+1) d H n)^2

/-- An unconditional comparison of the localized L² error to the
arithmetic variance. -/
theorem product_window_bound (hx : 0 < x) (hη : 0 < η) (hη' : η < 1/2)
    (hQ : 0 < Q) (hh : 4 * (H:ℝ) * Q ≤ x) :
    ((H:ℝ)/2)^2 * (∫ t in majorSet x Q, ‖products (primeBump hη hη') x t -
      ramanujanModel x Q (productProfile hη hη') t‖^2 ∂haarAddCircle) ≤
    windowSquares hη hη' x Q H := by
  have h := rational_integral_bound hx hQ hh
    (products (primeBump hη hη') x - ramanujanModel x Q (productProfile hη hη'))
  simp only [← ContinuousMap.sub_apply,productError_packet hx,progression_energy] at h ⊢
  exact h

theorem productMajor_of_windows (hx : 0 < x) (hη : 0 < η) (hη' : η < 1/2)
    (hQ : 0 < Q) (hH : 0 < H) (hh : 4 * (H:ℝ) * Q ≤ x)
    (hw : windowSquares hη hη' x Q H ≤ ((H:ℝ)*x/(4*Real.log x ^ 3))^2) :
    ProductMajor hη hη' x Q := by
  unfold ProductMajor
  refine le_of_mul_le_mul_left ?_ (by positivity : 0 < ((H:ℝ)/2)^2)
  refine (product_window_bound hx hη hη' hQ hh).trans (hw.trans (le_of_eq ?_))
  rw [← mul_pow]
  congr 1
  ring

/-- A sufficient criterion for the original middle tests with no
unknown cutoff, comparison function, or integral in its hypotheses. -/
theorem middleTests_of_windows
    (h : ∀ (η : ℝ) (hη : 0 < η) (hη' : η < 1/2), ∀ᶠ x in atTop,
      ∃ Q H : ℕ, 0 < Q ∧ 0 < H ∧ Real.log x ^ 8 ≤ Q ∧ (Q:ℝ)^2 ≤ x ∧
        4 * (H:ℝ) * Q ≤ x ∧ IntervalUniform (η/4) (η/2) x Q (1 / (Q:ℝ)^3) ∧
        ShiftMinor x η Q ∧
        windowSquares hη hη' x Q H ≤ ((H:ℝ)*x/(4*Real.log x ^ 3))^2) (ε : ℝ) :
    MiddleTests ε := by
  apply middleTests_of_rational_arcs
  intro η hη hη'
  filter_upwards [h η hη hη',eventually_gt_atTop 0] with x he hx
  obtain ⟨Q,H,hQ,hH,hl,hq,hh,hu,hm,hw⟩ := he
  exact ⟨Q,hl,hq,hu,hm,productMajor_of_windows hx hη hη' hQ hH hh hw⟩

end Multisets.PrimeFourier
