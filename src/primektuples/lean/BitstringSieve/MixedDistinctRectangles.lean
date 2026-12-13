import BitstringSieve.MixedColumnRatios

/-!
Two distinct rectangles. See DISTINCT_RECTANGLES.md.
The trace estimates and the counts in integer boxes are outside Lean.
-/
open Finset
namespace BitstringSieve.Mixed.DistinctRectangles

/-- Distinct coordinates leave exactly the complementary mask. -/
theorem remove_repeats {α : Type*} [DecidableEq α] (x X y Y : α) (v : ℝ) :
    (if x ≠ X ∧ y ≠ Y then v else 0) =
      v - (if x = X ∨ y = Y then v else 0) := by
  by_cases hx : x = X <;> by_cases hy : y = Y <;> simp [hx, hy]

/-- In a rectangle with both pairs distinct each corner is unique. -/
theorem unique_corner {α : Type*} (x X y Y : α) (hx : x ≠ X) (hy : y ≠ Y) :
    (x,y) ≠ (X,y) ∧ (x,y) ≠ (x,Y) ∧ (x,y) ≠ (X,Y) := by simp [hx, hy]

/-- The projections of equal corner sets coincide. -/
theorem match_rows {α : Type*} (x X a b : α) (hx : x ≠ X)
    (hu : x = a ∨ x = b) (hv : X = a ∨ X = b) :
    (a = x ∧ b = X) ∨ (b = x ∧ a = X) := by
  rcases hu with h | h <;> rcases hv with g | g
  · exact (hx (h.trans g.symm)).elim
  · exact Or.inl ⟨h.symm,g.symm⟩
  · exact Or.inr ⟨h.symm,g.symm⟩
  · exact (hx (h.trans g.symm)).elim

/-- Coinciding affine maps with a shared first column determine both coefficients. -/
theorem affine_match {F : Type*} [Field F] (u v a b y z : F) (hz : z ≠ 0)
    (h : ∀ t : F, u*t+v*y = a*t+b*z) : a = u ∧ b = v*y/z := by
  have h0 := h 0
  have h1 := h 1
  constructor
  · linear_combination h0 - h1
  · apply (eq_div_iff hz).mpr
    linear_combination -h0

/-- A slice in four coordinates with a second moment of order Q^6. -/
theorem slice_dimension : (6:ℤ)-1*3 = 4-1 := by norm_num

/-- On a rational hyperplane determinants of normal vectors vanish modulo
each prime at which both vectors describe the same plane. -/
theorem proportional_minor {R : Type*} [CommRing R] (a b c d t : R)
    (ha : a = t*c) (hb : b = t*d) : a*d-b*c = 0 := by rw [ha,hb]; ring

theorem small_minor (a b m : ℤ) (hm : 0 < m) (hl : |a-b| < m) (hd : m ∣ a-b) :
    a = b := by
  obtain ⟨k, hk⟩ := hd
  rw [hk, abs_mul, abs_of_pos hm] at hl
  have h : |k| < 1 := by
    by_contra! h
    exact (not_le.mpr hl) (by nlinarith)
  have hk0 : k = 0 := by rw [abs_lt] at h; omega
  rw [hk0, mul_zero] at hk
  exact sub_eq_zero.mp hk

/-- Difference of two rational slopes in the last two coordinates. -/
theorem slope_gap (a b c d : ℝ) (hb : 0 < b) (hd : 0 < d) :
    a/b-c/d = (a*d-c*b)/(b*d) := by field_simp; ring

/-- An integer relation of small height by pigeonholing dot products. -/
theorem short_relation {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → ℕ) (H : ℕ)
    (h : (Finset.univ : Finset ι).sum (fun i => H*x i) + 1 <
      Fintype.card (ι → Fin (H+1))) :
    ∃ a : ι → ℤ, (∃ i, a i ≠ 0) ∧ (∀ i, |a i| ≤ H) ∧
        ∑ i, a i * (x i : ℤ) = 0 := by
  classical
  let f : (ι → Fin (H+1)) → Fin ((∑ i, H*x i) + 1) := fun b =>
    ⟨∑ i, (b i).val * x i, Nat.lt_succ_of_le
      (sum_le_sum fun i _ => Nat.mul_le_mul_right _ (Nat.le_of_lt_succ (b i).isLt))⟩
  have hh : Fintype.card (Fin ((∑ i, H*x i) + 1)) < Fintype.card (ι → Fin (H+1)) := by
    simpa using h
  obtain ⟨b,c,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f hh
  refine ⟨fun i => ((b i).val : ℤ) - (c i).val, ?_, ?_, ?_⟩
  · by_contra! hn
    apply hne
    funext i
    exact Fin.ext (by have := hn i; omega)
  · intro i
    change |((b i).val : ℤ) - (c i).val| ≤ (H : ℤ)
    rw [abs_le]
    have := (b i).isLt
    have := (c i).isLt
    omega
  · have eq : ∑ i, (b i).val*x i = ∑ i, (c i).val*x i := congrArg Fin.val he
    simp only [sub_mul, sum_sub_distrib]
    apply sub_eq_zero.mpr
    exact_mod_cast eq

/-- Large first cut, intermediate first cut, and large second cut. -/
theorem plane_counts (a : ℝ) (ha : a ≤ 1/3) (hl : 1/4 ≤ a) :
    3-a ≤ 11/4 ∧ 1/3+2 ≤ (11:ℝ)/4 ∧ 4*a+2-2*a ≤ 11/4 ∧
    4*a+1 ≤ 11/4 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- After two cuts the last pair of projected coordinates is counted
by the spacing of reduced fractions. -/
theorem plane_budget (a b r : ℝ) (ha : a ≤ 1/3) (hb : b ≤ 1)
    (hr : 13/4 ≤ r) : 23/12 ≤ r-a-b ∧ 2-(r-a-b) ≤ 1/12 := by
  constructor <;> linarith

theorem box_budget (a l : ℝ) (ha : a ≤ 1/3) (hl : a+2*l = 1) :
    4*a + (a+3*l) ≤ 8/3 ∧ 4*a + (a+3*l) + 1/12 ≤ 11/4 ∧
    3+3*(1:ℝ)/4+3 = 27/4 := by
  refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem bad_pairs (b c r : ℝ) (hb : 1/4 ≤ b) (hc : c ≤ 3)
    (hd : b-c ≤ 3) (he : c ≤ b) (hp : 0 ≤ c) (hr : 7/2 ≤ r) (hu : b ≤ r) :
    5/4 ≤ min 1 c + min 1 (b-c) + min 1 (r-b) := by
  simp only [min_def]
  split_ifs <;> linarith

/-- At a saturated coordinate, at least one full set of collapse
conditions and at least three matching positions remain. -/
theorem saturated (n r m d : ℝ) (hn : 0 ≤ n) (hr : 0 ≤ r)
    (z : ℝ) (hc : r < 7/2 ∨ 5/4 ≤ z)
    (hz : 1 + max d (3*min 1 m) ≤ z) :
    37/48 * min 4 (n+r+m+d) ≤ n+r/2+z := by
  rcases le_total 1 m with h | h
  · rw [min_eq_left h] at hz
    linarith [min_le_left (4:ℝ) (n+r+m+d), le_max_right d (3*(1:ℝ))]
  · rw [min_eq_right h] at hz
    rcases hc with h0 | h0 <;>
      linarith [min_le_left (4:ℝ) (n+r+m+d), min_le_right (4:ℝ) (n+r+m+d),
        le_max_left d (3*m), le_max_right d (3*m)]

theorem unfilled (n r m d : ℝ) (hn : 0 ≤ n) (hr : 0 ≤ r) (hm : 0 ≤ m)
    (hd : 0 ≤ d) : 37/48 * min 4 (n+r+m+d) ≤ n+r/2+r+4*m+2*d := by
  linarith [min_le_right (4:ℝ) (n+r+m+d)]

theorem prime_saving :
    (4:ℝ)/2 + 5/4 = 13/4 ∧ (2-13/4)/2 = -(5:ℝ)/8 ∧
      (2-13/4)/8 = -(5:ℝ)/32 := by norm_num

theorem charge (m u n g e : ℕ) (hg : g ≤ n) (he : 2*e ≤ u)
    (hw : (m = 0 ∧ (2 ≤ u ∨ (1 ≤ u ∧ 1 ≤ n))) ∨
      (m = 1 ∧ 1 ≤ u+n) ∨ 2 ≤ m) :
    3*m+2*u+4*g+e+7 ≤ 7*(m+u+n) := by omega

/-- Eight times the logarithmic cost of the distinct rectangles. -/
noncomputable def loss (h r a k : ℝ) : ℝ :=
  16*k+4*(a+r)-8*h + max 0 (r-3*a) - min (a+r-h) (r-a) +
    max ((11/48)*(r-a)) (r-a-(37/12)*k)

noncomputable def repeated (h r a k : ℝ) : ℝ := 14*k+4*(a+r)-8*h

theorem row_free (h r t : ℝ) (hr : 1/2 ≤ r) (ht : h+r = 1+t)
    (hu : t < 1/10) (hs : 4*r ≤ 3*h+6*t) :
    r/5 < r-t-h/2 ∧ r-t-h/2 ≤ r/3 := by constructor <;> linarith

theorem row (h r a k t : ℝ) (ht : h+r = 1+t) (hu : t < 373/3921)
    (hs : 4*r ≤ 3*h+6*t) (he : a ≤ h-r+2*t)
    (ha : r-t-h/2 ≤ a) (hk : k ≤ t) :
    loss h r a k < 0 ∧ repeated h r a k < 0 := by
  unfold loss repeated
  simp only [max_def, min_def]
  split_ifs <;> constructor <;> linarith

theorem comparable (b a k : ℝ) (hu : b < 1034/1887)
    (he : a ≤ 2*(2*b-1)) (hc : b-4*k ≤ a) (hk : k ≤ 2*b-1) :
    loss b b a k < 0 ∧ repeated b b a k < 0 := by
  unfold loss repeated
  simp only [max_def, min_def]
  split_ifs <;> constructor <;> linarith

theorem separate (h r a k t : ℝ) (ht : h+r = 1+t) (hu : t < 613/8913)
    (hs : 4*r ≤ 3*h+6*t) (he : a ≤ t+h/2)
    (hc : 2*h-r-4*k ≤ a) (hk : k ≤ t) :
    loss h r a k < 0 ∧ repeated h r a k < 0 := by
  unfold loss repeated
  simp only [max_def, min_def]
  split_ifs <;> constructor <;> linarith

theorem separate_free (h r t : ℝ) (hr : 1/2 ≤ r) (ht : h+r = 1+t)
    (hu : t < 613/8913) (hs : 4*r ≤ 3*h+6*t) :
    2*r/3 ≤ t+h/2 ∧ t+h/2 < 3*r/4 := by constructor <;> linarith

theorem separate_long (h r t a : ℝ) (ht : h+r = 1+t)
    (hu : t < 613/8913) (hs : 3*h+6*t < 4*r) (ha : r/2 ≤ a) (hb : a ≤ 2*r/3) :
    (h-r+2*t-(r-a) < 0 ∧ 4*t-a < 0) ∨
    (h-r+2*t-a < 0 ∧ 4*t-r < 0 ∧ 2*t+a-r < 0 ∧
     2*t+3*a-r-h < 0 ∧ 4*t+2*a-r-h < 0) := by
  by_cases hc : 4*t < a
  · left; constructor <;> linarith
  · right; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

end BitstringSieve.Mixed.DistinctRectangles
