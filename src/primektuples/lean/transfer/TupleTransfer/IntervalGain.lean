import TupleTransfer.FactorInterval

/-!
# The least adaptive gain on a certified interval

The optimum over lines is piecewise linear in the hit total. Its
difference from line 3 decreases up to 3A, vanishes on [3A,4A],
and then increases. For totals at least 2A the absolute slope is
at most 1/12.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {H S I J : Finset ℕ} {x u v w y i j k n m h p q Q : ℕ} {a b d α β : ℝ}
variable {U : ℕ → Finset ℕ}

variable {A L B M V : ℝ}

def safeTotal (A L B : ℝ) := if 3*A ≤ L then L else min (3*A) (L+B)

def advantage (A M : ℝ) := bestLine A M - lineValue 3 A M

def gainSlope (k : ℕ) := (1:ℝ)/12 - 1 / ((k:ℝ)*(k+1))

theorem pivot_ge (ha : 0 < A) (hl : (k:ℝ)*A ≤ M) : k ≤ pivot A M :=
  (Nat.le_floor ((le_div_iff₀ ha).mpr hl)).trans (le_max_right _ _)

theorem slope_sign (hk : 0 < k) :
    (3 ≤ k → 0 ≤ gainSlope k) ∧ (k ≤ 3 → gainSlope k ≤ 0) := by
  have hp : (0:ℝ) < k := by positivity
  unfold gainSlope
  constructor
  · intro h
    have hh : (3:ℝ) ≤ k := by exact_mod_cast h
    exact sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num) (by nlinarith))
  · intro h
    have hh : (k:ℝ) ≤ 3 := by exact_mod_cast h
    exact sub_nonpos.mpr (one_div_le_one_div_of_le (by positivity) (by nlinarith))

theorem slope_bound (hk : 2 ≤ k) : -(1:ℝ)/12 ≤ gainSlope k ∧ gainSlope k ≤ 1/12 := by
  have hp : (2:ℝ) ≤ k := by exact_mod_cast hk
  unfold gainSlope
  have hh : 1 / ((k:ℝ)*(k+1)) ≤ 1/6 :=
    one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  exact ⟨by linarith only [hh],sub_le_self _ (by positivity)⟩

theorem gain_support (ha : 0 < A) (hm : A ≤ M) (V : ℝ) :
    advantage A V + gainSlope (pivot A V) * (M-V) ≤ advantage A M := by
  have hh := line_le_best ha.le hm (fun h => (ha.ne' h).elim) (pivot_pos A V)
  unfold advantage
  refine le_trans (le_of_eq ?_) (sub_le_sub hh (le_refl (lineValue 3 A M)))
  · unfold bestLine gainSlope lineValue
    simp only [Nat.cast_ofNat,div_eq_mul_inv,mul_inv]
    ring

theorem interval_gain (ha : 0 < A) (hl : 2*A ≤ L) (hm : L ≤ M) (hb : M ≤ L+B) :
    0 ≤ advantage A (safeTotal A L B) ∧
    advantage A (safeTotal A L B) ≤ advantage A M ∧
    advantage A M ≤ advantage A (safeTotal A L B) + B/12 := by
  let V := safeTotal A L B
  have hv : L ≤ V ∧ V ≤ L+B := by
    unfold V safeTotal
    split
    · exact ⟨le_rfl,hm.trans hb⟩
    next h => exact ⟨le_min (le_of_not_ge h) (hm.trans hb),min_le_right _ _⟩
  have hv' : A ≤ V := by linarith only [ha,hl,hv.1]
  refine ⟨sub_nonneg.mpr (line_le_best ha.le hv' (fun h => (ha.ne' h).elim) (by decide)),?_,?_⟩
  · refine le_trans (le_add_of_nonneg_right ?_) (gain_support ha (by linarith) V)
    obtain ⟨hs,ht⟩ := slope_sign (pivot_pos A V)
    have hsmall (h : V ≤ 3*A) : pivot A V ≤ 3 := by
      have hh := (pivot_range ha hv').1.trans h
      exact_mod_cast le_of_mul_le_mul_right hh ha
    have hlarge (h : 3*A ≤ V) : 3 ≤ pivot A V := pivot_ge ha (by simpa using h)
    by_cases h : 3*A ≤ L
    · have he : V = L := if_pos h
      exact mul_nonneg (hs (hlarge (he.symm ▸ h))) (sub_nonneg.mpr (he.trans_le hm))
    by_cases h' : 3*A ≤ L+B
    · have he : V = 3*A := by rw [show V = min (3*A) (L+B) from if_neg h,min_eq_left h']
      rw [le_antisymm (ht (hsmall he.le)) (hs (hlarge he.ge)),zero_mul]
    have he : V = L+B := by rw [show V = min (3*A) (L+B) from if_neg h,min_eq_right (le_of_not_ge h')]
    exact mul_nonneg_of_nonpos_of_nonpos (ht (hsmall (he.trans_le (le_of_not_ge h'))))
      (sub_nonpos.mpr (hb.trans_eq he.symm))
  · have hh := gain_support ha hv' M
    obtain ⟨hs,ht⟩ := slope_bound (pivot_ge (M := M) (k := 2) ha (by push_cast; linarith))
    rcases le_total M V with h|h
    · linarith only [hh,hv.2,hm,mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr h)]
    · linarith only [hh,hv.1,hb,mul_le_mul_of_nonpos_right ht (sub_nonpos.mpr h)]

end
end TupleTransfer.Lower.Collision
