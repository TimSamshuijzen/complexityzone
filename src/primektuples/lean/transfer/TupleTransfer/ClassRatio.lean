import TupleTransfer.FirstHits

/-!
# Comparing each residue with its actual mean

An upper bound in a progression and a lower bound before the trial
must use the same local density. It then cancels. A finite initial
segment of trials is handled directly by the Legendre remainder.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {H : Finset ℕ} {x u y i n m h g p q : ℕ} {K B : ℝ}
variable {d α γ c : ℝ} {z Y : ℕ → ℕ} {b t : ℕ → ℝ}
variable {w a l : ℕ} {E T δ : ℝ}

def balancedAt (H : Finset ℕ) (x i : ℕ) :=
  ∀ c : ZMod (trial i),
    (trial i:ℝ) * classCount H i (trial i) c (x+1) ≤ 399/200 * alive H x i

theorem balanced_of_errors (ha : Admissible H)
    (hu : ∀ c : ZMod (trial i), rel H i (trial i) c (x+1) ≤ 647/1000)
    (hl : -1 * rel H i 1 0 (x+1) ≤ 174/1000) :
    balancedAt H x i := by
  intro c
  have hp : (0:ℝ) < trial i := Nat.cast_pos.mpr (prm_pos _)
  have hd : 0 < dens H i := rho_pos ha _
  have ht : (0:ℝ) < ↑(x+1:ℕ)/trial i := by positivity
  have ht' : (0:ℝ) < ↑(x+1:ℕ)/↑(1:ℕ) := by positivity
  have hh := mul_le_mul_of_nonneg_right (hu c) (mul_pos ht hd).le
  have hb := mul_le_mul_of_nonneg_right hl (mul_pos ht' hd).le
  rw [rel_eq ha _ ht] at hh
  rw [mul_assoc,rel_eq ha _ ht',classCount_one] at hb
  simp only [Nat.cast_one,div_one] at hb
  have hj := mul_le_mul_of_nonneg_left hh hp.le
  rw [mul_sub,mul_left_comm (↑(trial i):ℝ) (647/1000),← mul_assoc, mul_div_cancel₀ _ hp.ne'] at hj
  unfold alive roughCount sifted
  linarith only [hj,hb,mul_pos (show (0:ℝ) < ↑(x+1:ℕ) by positivity) hd]

private theorem fixed_error (ha : Admissible H) (i : ℕ)
    (hp : 0 < p) (hc : p.Coprime (primorial (prm i))) :
    ∀ᶠ x in atTop, ∀ c : ZMod p, |rel H i p c (x+1)| ≤ 174/1000 := by
  have hd : 0 < dens H i := rho_pos ha _
  have hp' : (0:ℝ) < p := by positivity
  have hg := (tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop (R := ℝ))).atTop_mul_const (inv_pos.mpr hp')
  filter_upwards [(hg.atTop_mul_const hd).eventually_ge_atTop (1000 * legendreTerms H i)]
    with x hx
  intro c
  unfold rel
  rw [abs_div,abs_of_pos (show (0:ℝ) < ↑(x+1:ℕ)/p * dens H i by positivity),
    div_le_iff₀ (by positivity)]
  refine (classCount_bound H i p hp hc c (x+1)).trans ?_
  push_cast
  simp only [← div_eq_mul_inv] at hx
  change 1000 * (legendreTerms H i:ℝ) ≤ ((x:ℝ)+1)/p * dens H i at hx
  change (legendreTerms H i:ℝ) ≤ 174/1000 * (((x:ℝ)+1)/p * dens H i)
  linarith only [hx,Nat.cast_nonneg (α := ℝ) (legendreTerms H i)]

theorem balanced_prefix (ha : Admissible H) (n : ℕ) :
    ∀ᶠ x in atTop, ∀ i < n, balancedAt H x i := by
  induction n with
  | zero => exact Eventually.of_forall fun _ _ h => (Nat.not_lt_zero _ h).elim
  | succ n ih =>
    filter_upwards [ih,fixed_error ha n (prm_pos _) (coprime_prm_succ_primorial n),
      fixed_error ha n (by decide : 0 < 1) (Nat.coprime_one_left _)] with x he hu hl
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h|rfl
    · exact he _ h
    exact balanced_of_errors ha
      (fun c => ((abs_le.mp (hu c)).2).trans (by norm_num))
      (by linarith only [(abs_le.mp (hl 0)).1])

end
end TupleTransfer.Lower.Collision
