import BitstringSieve.MixedAnchorTails

/-!
Finite steps for CROSSING_CELLS.md. The arithmetic moment estimates and
their application to the signed average are outside Lean.
-/
open Finset
namespace BitstringSieve.Mixed.CrossingCells

/-- Two distinct rows and columns give just two intersections of the sides. -/
theorem crossings {α β : Type*} {x x' a : α} {y y' b : β}
    (hx : x ≠ x') (hy : y ≠ y') :
    (((a = x ∧ b ≠ y) ∨ (a ≠ x ∧ b = y)) ∧
     ((a = x' ∧ b ≠ y') ∨ (a ≠ x' ∧ b = y'))) ↔
      (a = x ∧ b = y') ∨ (a = x' ∧ b = y) := by
  constructor
  · rintro ⟨h, k⟩
    rcases h with ⟨e, _⟩ | ⟨_, e⟩ <;> rcases k with ⟨f, _⟩ | ⟨_, f⟩
    · exact (hx (e.symm.trans f)).elim
    · exact Or.inl ⟨e, f⟩
    · exact Or.inr ⟨f, e⟩
    · exact (hy (e.symm.trans f)).elim
  · rintro (⟨e, f⟩ | ⟨e, f⟩)
    · exact ⟨Or.inl ⟨e, f.symm ▸ hy.symm⟩, Or.inr ⟨e.symm ▸ hx, f⟩⟩
    · exact ⟨Or.inr ⟨e.symm ▸ hx.symm, f⟩, Or.inl ⟨e, f.symm ▸ hy⟩⟩

/-- The signed weight of a pair of shapes using a specified crossing factors. -/
theorem pinned {ι κ : Type*} (I : Finset ι) (J : Finset κ)
    (u : ι → ℝ) (v : κ → ℝ) (p : ι → Prop) (q : κ → Prop)
    [DecidablePred p] [DecidablePred q] :
    (∑ i ∈ I, ∑ j ∈ J, if p i ∧ q j then u i*v j else 0) =
      (∑ i ∈ I, if p i then u i else 0) * ∑ j ∈ J, if q j then v j else 0 := by
  rw [sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : p i <;> by_cases k : q j <;> simp [h, k]

/-- Count a pair hitting both intersections only once. -/
theorem crossing_union (p q : Prop) [Decidable p] [Decidable q] (a : ℝ) :
    (if p ∨ q then a else 0) =
    (if p then a else 0) + (if q then a else 0) - (if p ∧ q then a else 0) := by
  by_cases h : p <;> by_cases k : q <;> simp [h, k]

/-- Successive Cauchy bounds for a single prescribed private coordinate. -/
theorem product_fourth {ι : Type*} (I : Finset ι) (w u v : ι → ℝ)
    (hw : ∀ i ∈ I, 0 ≤ w i) :
    (∑ i ∈ I, w i * (u i * v i)^2)^2 ≤
      (∑ i ∈ I, w i * (u i)^4) * ∑ i ∈ I, w i * (v i)^4 := by
  have h := DirectionLags.weighted I w (fun i => (u i)^2) (fun i => (v i)^2) hw
  simpa only [mul_pow, ← pow_mul] using h

/-- Fourth moment of the full rectangle sum from degrees two and six. -/
theorem interpolate {ι : Type*} (I : Finset ι) (w u : ι → ℝ)
    (hw : ∀ i ∈ I, 0 ≤ w i) :
    (∑ i ∈ I, w i * (u i)^4)^2 ≤
      (∑ i ∈ I, w i * (u i)^2) * ∑ i ∈ I, w i * (u i)^6 := by
  have h := DirectionLags.weighted I w u (fun i => (u i)^3) hw
  simpa only [← pow_mul, show ∀ a : ℝ, a*a^3 = a^4 by intro a; ring] using h

/-- Expansion of the contribution with one common private corner.
The terms involving a deleted strip are kept separate. -/
theorem one_corner {ι : Type*} (I : Finset ι) (s d e : ι → ℝ) (u v : ℝ) :
    (∑ i ∈ I, s i * (u - d i) * (v - e i)) =
      (∑ i ∈ I, s i) * u * v -
      (∑ i ∈ I, s i * (d i * v + u * e i - d i * e i)) := by
  simp only [sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  ring

/-- Removing prescribed rows and columns from the two-corner product. -/
theorem two_corners {ι : Type*} (I : Finset ι) (u v : ι → ℝ)
    (bad : ι → ι → Prop) [∀ i j, Decidable (bad i j)] :
    (∑ i ∈ I, ∑ j ∈ I, if bad i j then 0 else u i * v j) =
      (∑ i ∈ I, u i) * (∑ j ∈ I, v j) -
       ∑ i ∈ I, ∑ j ∈ I, if bad i j then u i * v j else 0 := by
  rw [sum_mul]
  simp only [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases h : bad i j <;> simp [h]

/-- Cost of a matching. Each unit here represents 1/48 in the K exponent. -/
def loss (h : ℕ) : ℤ := if h = 0 then 34 else if h = 1 then 17 else 0

/-- a,b count private coordinates pinned by the other anchor, m counts
tied private pairs. A corner meeting a side and purely private matches
are treated by summing the two free coordinates first. -/
theorem matching_cost (a b m d : ℕ) (hd : d ≤ 1) (hp : 0 < a+b+d)
    (hc : 2 ≤ a+b+m+d) (hs : ¬(a+b = 1 ∧ m = 1 ∧ d = 0)) :
    48*(m : ℤ) - 24*((a:ℤ)+m) - 24*((b:ℤ)+m) +
    loss (a+m) + loss (b+m) - 48*d ≤ -14 := by
  unfold loss
  split_ifs <;> omega

/-- A nonnegative tail can be moved to a half threshold with an error. -/
theorem half_threshold (a b t : ℝ) (hb : 0 ≤ b) :
    (if t < a then a else 0) ≤
      2 * (if t/2 < b then b else 0) + 2 * |a-b| := by
  have h := le_abs_self (a-b)
  have k := abs_nonneg (a-b)
  split_ifs <;> linarith

/-- Only the side energies at the two removed positions enter this difference. -/
theorem side_change (s t a b : ℝ) :
    s*t - (s-a)*(t-b) = a*t + (s-a)*b := by ring

/-- The savings for the two crossings, the private corner and the moved tail. -/
theorem exponents :
    ((17:ℚ)/6)/2/4 = 17/48 ∧ (-1:ℚ)/2 + 17/48 = -7/48 ∧
    2*((-7:ℚ)/48) = -7/24 ∧ -1 + (17:ℚ)/24 = -7/24 ∧
    (1:ℚ)/144 - 7/48 = -5/36 := by
  norm_num

end BitstringSieve.Mixed.CrossingCells
