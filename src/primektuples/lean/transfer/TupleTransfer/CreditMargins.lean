import BitstringSieve.Basic

/-!
# Four intersections controlled by one-member totals

The scaled shared rate on {1,2,3}² has a constant part and four
nonnegative rectangle terms. The two sides of each rectangle can
be counted separately, even on a truncated progression.
-/

open Filter Topology Real
open Finset BitstringSieve

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {x u v w y i j k n m h p q d a b t L M : ℕ}

variable {A B C I : Finset ℕ}

def tally (A : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] : ℝ :=
  ∑ n ∈ A, if P n then (1:ℝ) else 0

def overlapLow (s l r : ℝ) := max 0 (l+r-s)
def overlapHigh (_s l r : ℝ) := min l r

theorem tally_not (A : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] :
    tally A (fun n => ¬ P n) = A.card - tally A P := by
  apply eq_sub_of_add_eq
  unfold tally
  rw [← sum_add_distrib]
  calc
    _ = ∑ _n ∈ A, (1:ℝ) := sum_congr rfl fun n _ => by by_cases h : P n <;> simp [h]
    _ = _ := by simp

theorem overlap_bounds (A : Finset ℕ) (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q] :
    overlapLow A.card (tally A P) (tally A Q) ≤ tally A (fun n => P n ∧ Q n) ∧
    tally A (fun n => P n ∧ Q n) ≤ overlapHigh A.card (tally A P) (tally A Q) := by
  unfold overlapLow overlapHigh tally
  refine ⟨max_le (sum_nonneg fun _ _ => by split <;> simp) ?_, le_min ?_ ?_⟩
  · rw [sub_le_iff_le_add, ← sum_add_distrib,
      show (A.card:ℝ) = ∑ _n ∈ A, (1:ℝ) by simp, ← sum_add_distrib]
    apply sum_le_sum
    intro n _
    by_cases h : P n <;> by_cases k : Q n <;> simp [h,k]
  · apply sum_le_sum
    intro n _
    by_cases h : P n <;> by_cases k : Q n <;> simp [h,k]
  · apply sum_le_sum
    intro n _
    by_cases h : P n <;> by_cases k : Q n <;> simp [h,k]

/-- Marginal counts at the two ends of the hit range on each side. -/
structure HitMargins where
  size : ℝ
  oneL : ℝ
  oneR : ℝ
  threeL : ℝ
  threeR : ℝ

def HitMargins.six (d : HitMargins) (f : ℝ → ℝ → ℝ → ℝ) :=
  f d.size d.threeL d.threeR

def HitMargins.credit (d : HitMargins) (f : ℝ → ℝ → ℝ → ℝ) :=
  (3*d.size + f d.size d.oneL d.oneR + f d.size d.oneL (d.size-d.threeR) +
    f d.size (d.size-d.threeL) d.oneR + 11*d.six f)/12

theorem HitMargins.floor_le (d : HitMargins) :
    d.size/4 + 11/12*d.six overlapLow ≤ d.credit overlapLow := by
  unfold credit overlapLow
  linarith only [le_max_left 0 (d.oneL+d.oneR-d.size),
    le_max_left 0 (d.oneL+(d.size-d.threeR)-d.size),
    le_max_left 0 (d.size-d.threeL+d.oneR-d.size)]

def labelMargins (A : Finset ℕ) (a b : ℕ → ℕ) : HitMargins :=
  ⟨A.card, tally A (fun n => a n = 1), tally A (fun n => b n = 1),
    tally A (fun n => a n = 3), tally A (fun n => b n = 3)⟩

def rectanglePay (a b : ℕ) : ℝ :=
  (3 + (if a = 1 ∧ b = 1 then 1 else 0) + (if a = 1 ∧ b ≠ 3 then 1 else 0) +
    (if a ≠ 3 ∧ b = 1 then 1 else 0) + 11*(if a = 3 ∧ b = 3 then 1 else 0))/12

theorem rectangle_bounds (A : Finset ℕ) (a b : ℕ → ℕ) :
    (labelMargins A a b).credit overlapLow ≤ ∑ n ∈ A, rectanglePay (a n) (b n) ∧
    (∑ n ∈ A, rectanglePay (a n) (b n)) ≤ (labelMargins A a b).credit overlapHigh ∧
    (labelMargins A a b).credit overlapLow +
      11/12*(tally A (fun n => a n = 3 ∧ b n = 3) -
        (labelMargins A a b).six overlapLow) ≤ ∑ n ∈ A, rectanglePay (a n) (b n) := by
  have h₁ := overlap_bounds A (fun n => a n = 1) (fun n => b n = 1)
  have h₂ := overlap_bounds A (fun n => a n = 1) (fun n => ¬ b n = 3)
  have h₃ := overlap_bounds A (fun n => ¬ a n = 3) (fun n => b n = 1)
  have h₄ := overlap_bounds A (fun n => a n = 3) (fun n => b n = 3)
  rw [tally_not] at h₂ h₃
  have he : (∑ n ∈ A, rectanglePay (a n) (b n)) =
      (3*A.card + tally A (fun n => a n = 1 ∧ b n = 1) +
        tally A (fun n => a n = 1 ∧ b n ≠ 3) + tally A (fun n => a n ≠ 3 ∧ b n = 1) +
        11*tally A (fun n => a n = 3 ∧ b n = 3))/12 := by
    simp only [rectanglePay,tally,← sum_div,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
    ring
  rw [he]
  simp only [HitMargins.credit,HitMargins.six,labelMargins]
  refine ⟨?_,?_,?_⟩ <;> linarith only [h₁.1,h₂.1,h₃.1,h₄.1,h₁.2,h₂.2,h₃.2,h₄.2]

end
end TupleTransfer.Lower.Collision
