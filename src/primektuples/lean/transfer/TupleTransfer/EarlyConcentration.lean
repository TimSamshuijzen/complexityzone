import TupleTransfer.ClassRatio
import TupleTransfer.RowSurvival

/-!
# A uniform concentration bound for a moving sieve

For an admissible pair, up to x^0.1617 each residue of each trial
prime contains at most 1.995 times the current mean population.
The loss of one unit of sieve depth uses the same step as the trial.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {H : Finset ℕ} {x u y i n m h g p q : ℕ} {K B : ℝ}
variable {d α γ c : ℝ} {z Y : ℕ → ℕ} {b t : ℕ → ℝ}
variable {w a l : ℕ} {E T δ : ℝ}

open Grid

def earlyCut := atExponent (1617/10000)

theorem early_depth : LogDepth earlyCut (1617/10000) := atExponent_depth (by norm_num)

private theorem lower_entry : PairTable.lo 371 = 1730408558 := by decide +kernel
private theorem upper_entry : PairTable.hi 311 = 6467011668 := by decide +kernel

theorem early_start (ha : Admissible H) (hk : H.card = 2) :
    Start H earlyCut (1617/10000) 45 (413/500) := by
  refine ⟨ha,by omega,by norm_num,by norm_num,by norm_num,by norm_num,early_depth,
    pair_late_classes ha hk,?_⟩
  filter_upwards [pair_grid (j := 371) ha hk early_depth (by norm_num)
    (by decide) (by decide) (by norm_num [height])] with x hx
  rw [lower_entry] at hx
  exact (mul_le_mul_of_nonneg_right (by norm_num :
    (413:ℝ)/500 ≤ 1 - (1730408558:ℝ)/10000000000)
    (mul_nonneg (by positivity) (rho_nonneg _ _))).trans hx

private theorem grid_step {C : ℝ} (hk : H.card = 2)
    (P : Setup H (slack 10000000000) (1/↑(10000000000:ℕ)) C)
    (hn : P.N ≤ i) (hb : P.B < log (↑(x+1:ℕ):ℝ))
    (hw : (height 60 371)^H.card ≤ P.w (i+1) ↑(x+1:ℕ)) : balancedAt H x i := by
  have hc : Certificate H.card 60 10000000000 840 20000 32000 PairTable.lo PairTable.hi :=
    by rw [hk]; exact PairTable.certificate
  have ht : (0:ℝ) < ↑(x+1:ℕ) := by positivity
  obtain ⟨hq,hv,-⟩ := P.child hn ht hb (by norm_num [height] : 1 < height 60 371) hw
  rw [show height 60 371 - 1 = height 60 311 by norm_num [height]] at hv
  refine balanced_of_errors P.adm (fun c => ?_) ?_
  · have hp : (0:ℝ) < trial i := Nat.cast_pos.mpr (prm_pos _)
    have h := (hc.proves P i hn 311 (by decide) (by decide)).1 (prm_pos _)
      (coprime_prm_succ_primorial i) c (x+1) (div_pos ht hp) hq hv
    rw [one_mul,upper_entry] at h
    exact h.trans (by norm_num)
  · have h := (hc.proves P i hn 371 (by decide) (by decide)).2 (by decide : 0 < 1)
      (Nat.coprime_one_left _) 0 (x+1) (by positivity) (by simpa using hb)
      (by simpa using hw.trans (P.w_step hn hb).1)
    rw [lower_entry] at h
    exact h.trans (by norm_num)

theorem pair_concentration (ha : Admissible H) (hk : H.card = 2) :
    ∀ᶠ x in atTop, ∀ i, trial i ≤ earlyCut x → balancedAt H x i := by
  have hd : 0 < H.card := by omega
  obtain ⟨C,hC,hC'⟩ := choose_scale ha hd (by norm_num : (0:ℝ) < 1617/10000)
    (by norm_num [height] : 0 < height 60 371) (by norm_num [height])
  obtain ⟨P⟩ := setup_exists ha hd (slack_lt (by decide : 0 < 10000000000))
    (by positivity : (0:ℝ) < 1/↑(10000000000:ℕ)) hC
  filter_upwards [balanced_prefix ha P.N,size_lower P early_depth (by norm_num) hC']
    with x hsmall hx
  intro i hi
  rcases lt_or_ge i P.N with h|h
  · exact hsmall _ h
  have hj : i+1 ≤ Depth.cutoff (earlyCut x) :=
    Nat.le_of_lt_succ (prm_strictMono.lt_iff_lt.mp (hi.trans_lt (Depth.cutoff_spec _)))
  refine grid_step hk P h (by simpa using hx.2.1) ?_
  rw [Nat.cast_add,Nat.cast_one]
  exact hx.2.2.trans (mul_le_mul_of_nonneg_right (rho_antitone H (prm_strictMono.monotone hj))
    (div_pos (pow_pos (sub_pos.mpr hx.2.1) _) P.cp).le)

end
end TupleTransfer.Lower.Collision
