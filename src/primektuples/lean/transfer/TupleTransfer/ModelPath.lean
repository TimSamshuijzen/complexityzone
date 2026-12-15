import TupleTransfer.ModelPotential

/-!
# An extinguishing path on the actual prime frequencies

The abstract count is normalized by M, so the frequency f = k/p is
already an absolute bound on one normalized drop. A weighted charge
at threshold 2^j can occur only below exp(-q j). Telescope there.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower.Model

noncomputable section

variable {q : ℕ → ℝ} {J : Finset ℕ} {j : ℕ} {r f d : ℝ}

variable {H : Finset ℕ} {u y i : ℕ}

def path (H : Finset ℕ) (u : ℕ) (J : Finset ℕ) (q : ℕ → ℝ) (d : ℝ) : ℕ → ℝ
  | 0 => d
  | i+1 => if Depth.cutoff u ≤ i then step J q (path H u J q d i) (freq H i) else d

theorem path_start (H : Finset ℕ) (u : ℕ) (J : Finset ℕ) (q : ℕ → ℝ) (d : ℝ)
    (hi : i ≤ Depth.cutoff u) : path H u J q d i = d := by
  cases i with
  | zero => rfl
  | succ i => rw [path,if_neg (by omega)]

theorem path_step (J : Finset ℕ) (q : ℕ → ℝ) (d : ℝ) (hi : Depth.cutoff u ≤ i) :
    path H u J q d (i+1) = step J q (path H u J q d i) (freq H i) := by
  rw [path,if_pos hi]

theorem path_nn (H : Finset ℕ) (u : ℕ) (J : Finset ℕ) (q : ℕ → ℝ) (hd : 0 ≤ d) (i : ℕ) :
    0 ≤ path H u J q d i := by
  cases i with
  | zero => exact hd
  | succ i =>
    rw [path]
    split
    · exact step_nn _ _ _ _
    exact hd

theorem path_anti (H : Finset ℕ) (u : ℕ) (J : Finset ℕ) (q : ℕ → ℝ) (hd : 0 ≤ d) :
    Antitone (path H u J q d) := by
  apply antitone_nat_of_succ_le
  intro i
  by_cases h : Depth.cutoff u ≤ i
  · rw [path_step J q d h]
    exact step_le _ _ (path_nn _ _ _ _ hd _) (freq_nn _ _)
  rw [path_start _ _ _ _ _ (by omega : i+1 ≤ Depth.cutoff u),
    path_start _ _ _ _ _ (by omega : i ≤ Depth.cutoff u)]

theorem path_zero (hu : u ≤ y) (hd : 0 ≤ d) (hd' : d ≤ 1) (hq : ∀ j ∈ J, 0 ≤ q j)
    (hm : ∀ i ∈ stages u y, ∀ j ∈ J, dyadic j * freq H i ≤ 1)
    (hp : d + ∑ j ∈ J, 2 * (q j + 1) / dyadic j < ∑ i ∈ stages u y, freq H i) :
    path H u J q d (Depth.cutoff y) = 0 := by
  let R := path H u J q d
  by_contra hn
  have he : 0 < R (Depth.cutoff y) := lt_of_le_of_ne (path_nn _ _ _ _ hd _) (Ne.symm hn)
  have hh (i : ℕ) (hi : i ∈ stages u y) :
      freq H i ≤ potential J q (R i) - potential J q (R (i+1)) := by
    have hg : 0 < R (i+1) := he.trans_le (path_anti H u J q hd (mem_Ico.mp hi).2)
    have hs : R (i+1) = step J q (R i) (freq H i) := path_step J q d (mem_Ico.mp hi).1
    rw [hs] at hg ⊢
    exact step_pays (path_nn _ _ _ _ hd _) (freq_nn H i) (hm i hi) hg
  have hs := sum_le_sum hh
  rw [stages,Depth.telescope (fun i => potential J q (R i)) (cutoff_mono hu),
    show R (Depth.cutoff u) = d from path_start _ _ _ _ _ le_rfl] at hs
  exact (not_le.mpr hp) (hs.trans
    ((sub_le_self _ (potential_nn J q he.le)).trans (potential_le hq hd')))

def weighted (H : Finset ℕ) (u y : ℕ) (R : ℕ → ℝ) (A : ℝ) :=
  ∑ i ∈ stages u y, if (1 + A * freq H i) * R (i+1) < R i then freq H i * R (i+1) else 0

theorem path_bound (H : Finset ℕ) (hu : u ≤ y) (hd : 0 ≤ d) (hj : j ∈ J) (q : ℕ → ℝ) :
    dyadic j * weighted H u y (path H u J q d) (dyadic j) ≤ exp (-q j) := by
  let R := path H u J q d
  let V (i : ℕ) := min (R i) (exp (-q j))
  have hh (i : ℕ) (hi : i ∈ stages u y) :
      dyadic j * (if (1 + dyadic j * freq H i) * R (i+1) < R i then
        freq H i * R (i+1) else 0) ≤ V i - V (i+1) := by
    have ha : R (i+1) ≤ R i := path_anti H u J q hd (Nat.le_succ i)
    unfold V
    split
    · rename_i he
      have ht : R i ≤ exp (-q j) := by
        by_contra! h
        have hs : R (i+1) = step J q (R i) (freq H i) := path_step J q d (mem_Ico.mp hi).1
        rw [hs] at he
        exact (not_le.mpr he) (guarded hj (freq_nn _ _) h)
      rw [min_eq_left ht,min_eq_left (ha.trans ht)]
      linarith only [he]
    rw [mul_zero]
    exact sub_nonneg.mpr (min_le_min_right _ ha)
  have he := sum_le_sum hh
  rw [← mul_sum,stages,Depth.telescope V (cutoff_mono hu)] at he
  exact he.trans ((sub_le_self _ (le_min (path_nn H u J q hd _) (exp_pos _).le)).trans
    (min_le_right _ _))

end
end TupleTransfer.Lower.Model
