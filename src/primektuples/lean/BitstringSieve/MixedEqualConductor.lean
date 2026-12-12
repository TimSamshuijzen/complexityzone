import BitstringSieve.MixedAccumulation

/-!
The local unit matching matrix and its projections onto equal
conductor supports. The diagonal unit action distinguishes inverse
characters within the doubly centered part. See EQUAL_CONDUCTOR.md.
-/
open Finset
namespace BitstringSieve.Mixed.EqualConductor
noncomputable section

variable {p : ℕ} [Fact p.Prime]

def units (p : ℕ) [Fact p.Prime] : Finset (ZMod p) :=
  univ.erase 0

def hit (h x y : ZMod p) : ℝ := if x+h = y then 1 else 0

theorem row (h x : ZMod p) :
    ∑ y ∈ units p, hit h x y = if x+h = 0 then 0 else 1 := by
  by_cases hx : x+h = 0 <;> simp [units, hit, hx]

theorem column (h y : ZMod p) :
    ∑ x ∈ units p, hit h x y = if y = h then 0 else 1 := by
  have he (x : ZMod p) : x+h = y ↔ x = y-h := eq_sub_iff_add_eq.symm
  by_cases hy : y = h <;> simp [units, hit, he, sub_eq_zero, hy]

theorem mass (h : ZMod p) (hh : h ≠ 0) :
    ∑ x ∈ units p, ∑ y ∈ units p, hit h x y = (p : ℝ)-2 := by
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_le
  have card : ((units p).card : ℝ) = (p : ℝ)-1 := by
    simp [units, card_erase_of_mem, ZMod.card, Nat.cast_sub hp]
  have he (x : ZMod p) : (if x+h = 0 then (0 : ℝ) else 1) =
      1 - (if x = -h then 1 else 0) := by
    by_cases h' : x = -h <;> simp [add_eq_zero_iff_eq_neg, h']
  have hm : -h ∈ units p := by simp [units, hh]
  simp_rw [row, he]
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, card]
  simp [hm]
  ring

/-- Average over simultaneous multiplication of the two arguments,
before subtracting the constant component. -/
theorem dilation (h x y : ZMod p) (hh : h ≠ 0) :
    ∑ u ∈ units p, hit h (u*x) (u*y) = if x = y then 0 else 1 := by
  by_cases he : x = y
  · subst y
    simp [hit, hh]
  have hs : y-x ≠ 0 := sub_ne_zero.mpr (Ne.symm he)
  have e (u : ZMod p) : u*x+h = u*y ↔ u = h/(y-x) := by
    rw [eq_div_iff hs, mul_sub]
    constructor <;> intro H <;> linear_combination -H
  have hm : h/(y-x) ∈ units p := by simp [units, div_ne_zero hh hs]
  simp [hit, he, e, hm]

def constantPart (p : ℕ) : ℝ := ((p : ℝ)-2)/((p : ℝ)-1)^2

/-- Local kernel after retaining the two matching statuses, both
principal or both nonprincipal. -/
def equalPart (h x y : ZMod p) : ℝ :=
  hit h x y - (∑ t ∈ units p, hit h x t)/((p : ℝ)-1) -
    (∑ t ∈ units p, hit h t y)/((p : ℝ)-1) + 2 * constantPart p

def inversePart (h x y : ZMod p) : ℝ :=
  (∑ u ∈ units p, hit h (u*x) (u*y))/((p : ℝ)-1) - constantPart p

theorem equal_formula (h x y : ZMod p) :
    equalPart h x y = hit h x y - 2/((p : ℝ)-1)^2 +
      ((if x+h = 0 then 1 else 0) + (if y = h then 1 else 0) : ℝ)/((p : ℝ)-1) := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hd : (p : ℝ)-1 ≠ 0 := by linarith
  rw [equalPart, row, column, constantPart]
  split_ifs <;> field_simp <;> ring

theorem inverse_formula (h x y : ZMod p) (hh : h ≠ 0) :
    inversePart h x y = (1-((p : ℝ)-1)*(if x = y then 1 else 0))/((p : ℝ)-1)^2 := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hd : (p : ℝ)-1 ≠ 0 := by linarith
  rw [inversePart, dilation h x y hh, constantPart]
  split_ifs <;> field_simp <;> ring

/-- The three local weights on an actual match of units. -/
theorem match_weights (h x y : ZMod p) (hh : h ≠ 0) (hx : x ≠ 0)
    (hy : y ≠ 0) (hm : x+h = y) :
    equalPart h x y = 1 - 2/((p : ℝ)-1)^2 ∧
    equalPart h x y - constantPart p = 1 - (p : ℝ)/((p : ℝ)-1)^2 ∧
    equalPart h x y - constantPart p - inversePart h x y =
      1 - ((p : ℝ)+1)/((p : ℝ)-1)^2 := by
  have h₁ : y ≠ h := by rw [← hm]; simpa
  have h₂ : x ≠ y := by rw [← hm]; simpa
  rw [equal_formula, inverse_formula h x y hh]
  simp [hit, hm, hy, h₁, h₂, constantPart]
  constructor <;> ring

/-- For a matched pair the five local status weights sum to one.
The three middle terms are the two unequal statuses and the
nonprincipal inverse pair. -/
theorem partition_weights (p : ℕ) [Fact p.Prime] :
    constantPart p + 3 / ((p : ℝ)-1)^2 +
      (1 - ((p : ℝ)+1) / ((p : ℝ)-1)^2) = 1 := by
  unfold constantPart
  ring

/-- Taking products of the matched local entries gives the joint
weight at a unit match. The local matrix is indexed by the prime. -/
theorem product_match (S : Finset ℕ) (H X Y : (p : ℕ) → ZMod p)
    (hp : ∀ p ∈ S, p.Prime)
    (hh : ∀ p ∈ S, H p ≠ 0) (hx : ∀ p ∈ S, X p ≠ 0)
    (hy : ∀ p ∈ S, Y p ≠ 0) (hm : ∀ p ∈ S, X p + H p = Y p) :
    (∏ p ∈ S.attach, @equalPart p.val ⟨hp p.val p.property⟩
      (H p.val) (X p.val) (Y p.val)) =
    ∏ p ∈ S, (1 - 2 / ((p : ℝ)-1)^2) := by
  rw [← prod_attach S (fun p => (1 - 2 / ((p : ℝ)-1)^2))]
  refine prod_congr rfl fun p _ => ?_
  letI : Fact p.val.Prime := ⟨hp p.val p.property⟩
  exact (match_weights _ _ _ (hh _ p.property) (hx _ p.property)
    (hy _ p.property) (hm _ p.property)).1

/-- A finite sum over pairs, with the matched part separated and
the unmatched pairs bounded in absolute value. -/
theorem off_bound {ι : Type*} (T : Finset ι) (matched : ι → Prop)
    [DecidablePred matched] (mass kernel : ι → ℝ) (w : ℝ)
    (hm : ∀ i ∈ T, matched i → kernel i = w) :
    |(∑ i ∈ T, mass i * kernel i) - w * ∑ i ∈ T.filter matched, mass i| ≤
      ∑ i ∈ T.filter (fun i => ¬matched i), |mass i * kernel i| := by
  have he : (∑ i ∈ T.filter matched, mass i * kernel i) =
      w * ∑ i ∈ T.filter matched, mass i := by
    rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    obtain ⟨hit, him⟩ := mem_filter.mp hi
    rw [hm i hit him, mul_comm]
  rw [← sum_filter_add_sum_filter_not T matched (fun i => mass i * kernel i),
    he, add_sub_cancel_left]
  exact abs_sum_le_sum_abs _ _

open Filter
open scoped Topology

/-- Even when the selected block has weight tending to zero, its
normalized discrepancy has precisely the original cancellation target
if the normalized remainder tends to zero. -/
theorem comparison_iff (block gap w Z : ℕ → ℝ)
    (hw : ∀ n, w n ≠ 0)
    (hr : Tendsto (fun n => (block n - w n * gap n) / (w n * Z n)) atTop (𝓝 0)) :
    Tendsto (fun n => block n / (w n * Z n)) atTop (𝓝 0) ↔
      Tendsto (fun n => gap n / Z n) atTop (𝓝 0) := by
  have he (n : ℕ) : (block n - w n * gap n) / (w n * Z n) =
      block n / (w n * Z n) - gap n / Z n := by
    rw [sub_div, mul_div_mul_left _ _ (hw n)]
  simp_rw [he] at hr
  constructor
  · intro h
    simpa using h.sub hr
  · intro h
    simpa using hr.add h

end
end BitstringSieve.Mixed.EqualConductor
