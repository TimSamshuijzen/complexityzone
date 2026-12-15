import TupleTransfer.Bootstrap

/-!
# A checkable grid of upper and lower sieve errors

Depths are j/M, errors are integer multiples of 1/D. A row is
certified by integer multiplication. Only the lower side can use
the trivial bound of 1, since a count cannot be negative.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower

noncomputable section

variable {H : Finset ℕ} {S δ C s : ℝ}

namespace Grid

variable {M D J j : ℕ} {l u : ℕ → ℕ}

def height (M j : ℕ) := (j:ℝ) / M
def slack (D : ℕ) := ((D:ℝ)+1) / D

def validCost (k D j v w r : ℕ) : Bool :=
  decide (0 < w ∧ w ≤ v ∧ (D+1)*(w+r)*(j+1)^k ≤ D*(v+r)*j^k)

def validRow (k M D : ℕ) (l u : ℕ → ℕ) (j : ℕ) : Bool :=
  validCost k D j (u j) (u (j+1)) (l (j-M)) &&
  (decide (l (j-M) = D) || decide (3*M ≤ j)) &&
  (decide (l j = D) || (decide (3*M ≤ j) &&
    validCost k D j (l j) (l (j+1)) (u (j-M))))

theorem slack_lt (hD : 0 < D) : 1 < slack D := by
  rw [slack,lt_div_iff₀ (by positivity)]
  linarith

theorem height_lt (hM : 0 < M) (hj : 2*M ≤ j) : 1 < height M j := by
  rw [height,lt_div_iff₀ (by positivity),one_mul]
  exact_mod_cast (show M < j by omega)

theorem height_sub (hM : 0 < M) (hj : M ≤ j) : height M j - 1 = height M (j-M) := by
  rw [height,height,Nat.cast_sub hj,sub_div,div_self (by positivity : (M:ℝ) ≠ 0)]

variable {P : Setup H (slack D) (1/D) C} {N : ℕ}

theorem apply_cost {v w r : ℕ} (hM : 0 < M) (hD : 0 < D)
    (hj : 2*M ≤ j) (hs : s = 1 ∨ s = -1)
    (hc : validCost H.card D j v w r = true)
    (hb : P.Through N s (height M (j+1)) ((w:ℝ)/D))
    (hk : ∀ i, P.N ≤ i → i < N → P.Bound i (-s) (height M (j-M)) ((r:ℝ)/D)) :
    P.Through N s (height M j) ((v:ℝ)/D) := by
  obtain ⟨hw,hv,hh⟩ := of_decide_eq_true hc
  refine Setup.descend (f := (r:ℝ)/D) hs (height_lt hM hj)
    (div_le_div_of_nonneg_right (by exact_mod_cast hw) (by positivity)) (by positivity)
    (div_le_div_of_nonneg_right (by exact_mod_cast hv) (by positivity)) ?_ hb ?_
  · rw [slack,height,height,Nat.cast_add,Nat.cast_one,div_pow,div_pow,← add_div,← add_div]
    have hr : ((D:ℝ)+1)*(w+r:ℝ)*(j+1:ℝ)^H.card ≤ (D:ℝ)*(v+r:ℝ)*(j:ℝ)^H.card := by
      exact_mod_cast hh
    field_simp
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ (D:ℝ) * (M:ℝ)^H.card)]
  rw [height_sub hM (by omega : M ≤ j)]
  exact hk

def State (P : Setup H S δ C) (M D J : ℕ) (l u : ℕ → ℕ) (i : ℕ) :=
  ∀ j, 2*M ≤ j → j ≤ J →
    P.Bound i 1 (height M j) ((u j:ℝ)/D) ∧ P.Bound i (-1) (height M j) ((l j:ℝ)/D)

theorem run (hM : 0 < M) (hD : 0 < D)
    (hr : ∀ j, 2*M ≤ j → j < J → validRow H.card M D l u j = true)
    (ho : ∀ i, P.N ≤ i → i < N → State P M D J l u i)
    (hu : P.Through N 1 (height M J) ((u J:ℝ)/D))
    (hl : P.Through N (-1) (height M J) ((l J:ℝ)/D)) :
    ∀ j, 2*M ≤ j → j ≤ J →
      P.Through N 1 (height M j) ((u j:ℝ)/D) ∧
      P.Through N (-1) (height M j) ((l j:ℝ)/D) := by
  intro j hj hj'
  induction hj' using Nat.decreasingInduction with
  | self => exact ⟨hu,hl⟩
  | of_succ j hj' ih =>
    obtain ⟨hu',hl'⟩ := ih (by omega)
    have h := hr j hj hj'
    simp only [validRow,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨hc,ha⟩,hb⟩ := h
    constructor
    · refine apply_cost hM hD hj (Or.inl rfl) hc hu' ?_
      intro i hi hi'
      rcases ha with ha|ha
      · rw [ha,div_self (by positivity : (D:ℝ) ≠ 0)]
        exact P.bottom _ _
      exact (ho i hi hi' _ (by omega : 2*M ≤ j-M) (by omega)).2
    rcases hb with hb|⟨hj'',hc'⟩
    · rw [hb,div_self (by positivity : (D:ℝ) ≠ 0)]
      exact fun _ _ _ => P.bottom _ _
    refine apply_cost hM hD hj (Or.inr rfl) hc' hl' ?_
    intro i hi hi'
    rw [neg_neg]
    exact (ho i hi hi' _ (by omega : 2*M ≤ j-M) (by omega)).1

end Grid

end
end TupleTransfer.Lower
