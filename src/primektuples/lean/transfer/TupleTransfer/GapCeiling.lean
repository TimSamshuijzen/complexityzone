import TupleTransfer.GapSetup

/-!
# Using the pair certificate uniformly down to the square root

At relative depth at least two use row 120. If a prime step crosses
below that depth, bound the count by its value at the preceding step.
The jump bound then controls the density paid at that step.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.ShortGaps
open Lower Lower.Grid
noncomputable section

abbrev D : ℕ := 10000000000

variable {H : Finset ℕ} {C : ℝ} (P : Setup H (slack D) (1/D) C) {x n : ℕ}

private theorem certified (hk : H.card = 2) (hn : P.N ≤ n)
    (hb : P.B < log (x+1:ℝ)) (hw : n = P.N ∨ 4 ≤ P.w n (x+1:ℝ)) :
    roughCount H (prm n) x ≤ 11.07 * ((x+1:ℝ)*Lower.dens H n) := by
  let c : ZMod 1 := 0
  have hp : (0:ℝ) < ↑(x+1:ℕ)/↑(1:ℕ) := by positivity
  have hb' : P.B < log (↑(x+1:ℕ)/↑(1:ℕ)) := by simpa using hb
  have hr : rel H n 1 c (x+1) ≤ 10.07 := by
    rcases hw with rfl|hw
    · have h := P.initial (by decide : 0 < 1) (Nat.coprime_one_left _) c (x+1) hp hb'
      refine (le_abs_self _).trans ((le_mul_of_one_le_right (abs_nonneg _)
        (le_add_of_nonneg_right (by positivity))).trans (h.trans ?_))
      norm_num [D]
    have hc : Certificate H.card 60 D 840 20000 32000 PairTable.lo PairTable.hi := by
      rw [hk]
      exact PairTable.certificate
    have hg : height 60 120 ^ H.card ≤ P.w n (↑(x+1:ℕ)/↑(1:ℕ)) := by
      norm_num [height,hk]
      exact hw
    have hu := (hc.proves P n hn 120 le_rfl (by decide)).1 (by decide : 0 < 1)
      (Nat.coprime_one_left _) c (x+1) hp hb' hg
    rw [one_mul,PairTable.at_120] at hu
    exact hu.trans (by norm_num [D])
  have ht := mul_le_mul_of_nonneg_right hr (mul_pos hp
    (show 0 < Lower.dens H n from rho_pos P.adm _)).le
  rw [rel_eq P.adm c hp,classCount_one,Nat.cast_one,div_one,Nat.cast_add,Nat.cast_one] at ht
  unfold roughCount sifted
  linarith only [ht]

/-- At each step the density need only be bounded at the final cutoff.
The lower bound on Y absorbs an earlier crossing of the grid boundary. -/
theorem sieve_ceiling (hk : H.card = 2) (hn : P.N ≤ n)
    (hb : P.B < log (x+1:ℝ)) (Y : ℝ)
    (hy : 4 * slack D * C ≤ Y * (log (x+1:ℝ)-P.B)^2)
    (hd : Lower.dens H n ≤ Y) :
    roughCount H (prm n) x ≤ 11.07 * ((x+1:ℝ)*Y) := by
  induction n, hn using Nat.le_induction with
  | base =>
    exact (certified P hk le_rfl hb (Or.inl rfl)).trans (by gcongr)
  | succ i hi ih =>
    by_cases h : 4 ≤ P.w (i+1) (x+1:ℝ)
    · exact (certified P hk (Nat.le_succ_of_le hi) hb (Or.inr h)).trans (by gcongr)
    have hw := (P.w_step hi hb).2.trans
      (mul_le_mul_of_nonneg_left (not_le.mp h).le (zero_lt_one.trans (slack_lt
        (by decide : 0 < D))).le)
    rw [Setup.w,sizeAt,hk,← mul_div_assoc,div_le_iff₀ P.cp] at hw
    have hprev : Lower.dens H i ≤ Y := by
      apply le_of_mul_le_mul_right _ (sq_pos_of_pos (sub_pos.mpr hb))
      linarith only [hw,hy]
    exact (Nat.cast_le.mpr (card_le_card (sifted_anti H x (prm_lt_succ i).le))).trans (ih hprev)

end
end TupleTransfer.ShortGaps
