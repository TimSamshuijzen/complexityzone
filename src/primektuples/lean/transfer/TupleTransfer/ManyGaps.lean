import TupleTransfer.GapMass

/-!
# Many short even gaps carry many prime pairs

The lower bound for the triangular average and the uniform second moment
give a positive proportion of distinct gaps, for every sufficiently large x.
The set of gaps may change with x.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.ShortGaps
noncomputable section

/-- Use all prime pairs as a majorant, even if the subset S was selected
by a more restrictive condition. -/
theorem count_of_mass {x H : ℕ} {S : Finset ℕ} {t : ℝ} (hH : 0 < H)
    (ht : 0 ≤ t) (hsub : S ⊆ Icc 1 H) (hl : t * H ≤ ∑ d ∈ S, score x d)
    (hs : ∑ d ∈ Icc 1 H, score x d ^ 2 ≤ H * momentBound) :
    t^2 / momentBound * H ≤ (S.card:ℝ) := by
  have hp : (0:ℝ) < H := by exact_mod_cast hH
  have hs' := (sum_le_sum_of_subset_of_nonneg hsub
    (f := fun d => score x d ^ 2) (fun d _ _ => sq_nonneg _)).trans hs
  have hcs := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (score x)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hcs
  have hsq := (pow_le_pow_left₀ (mul_nonneg ht hp.le) hl 2).trans
    (hcs.trans (mul_le_mul_of_nonneg_left hs' (Nat.cast_nonneg _)))
  rw [div_mul_eq_mul_div,div_le_iff₀ moment_pos]
  apply le_of_mul_le_mul_left _ hp
  linarith only [hsq]

/-- Finite passage from an average to a count of distinct gaps. -/
theorem count_of_mean {x H : ℕ} {c b : ℝ} (hx : 1 < x) (hH : 0 < H)
    (hc : 0 ≤ c) (hb : c/2 < b) (hm : b < mean x H)
    (hs : ∑ d ∈ Icc 1 H, score x d ^ 2 ≤ H * momentBound) :
    ((b-c/2)/2)^2 / momentBound * H ≤ ((rich x H c).card:ℝ) := by
  have hp : (0:ℝ) < H := by exact_mod_cast hH
  rw [mean,lt_div_iff₀ (by positivity),mul_div_assoc] at hm
  have hmass := hm.trans_le (mass_upper hx hc H)
  have hl : (b-c/2)/2 * H ≤ ∑ d ∈ rich x H c, score x d := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [hmass]
  have hsub : rich x H c ⊆ Icc 1 H := by
    intro d hd
    exact Ico_subset_Icc_self (mem_filter.mp hd).1
  exact count_of_mass hH (by linarith only [hb]) hsub hl hs

/-- Every window with positive room after the diagonal loss admits an
explicit density at any threshold c strictly below twice the lower mean. -/
theorem many {w : ℕ → ℕ} {a c b : ℝ} (hw : Window w a)
    (hc : 0 ≤ c) (hb : c/2 < b) (hb' : b < 1-a) :
    ∀ᶠ x : ℕ in atTop,
      ((b-c/2)/2)^2 / momentBound * w x ≤ ((rich x (w x) c).card:ℝ) := by
  filter_upwards [lower hw hb',hw.positive,eventually_gt_atTop 1,score_second] with x hm hp hx hs
  exact count_of_mean hx hp hc hb hm (hs _)

def logWindow (C : ℝ) (x : ℕ) := ⌈C * log x⌉₊

theorem log_window {C : ℝ} (hC : 0 < C) : Window (logWindow C) (1/C) := by
  have hl := Mertens.log_grows.eventually_gt_atTop 0
  have ht : Tendsto (fun x : ℕ => (logWindow C x:ℝ) / log x) atTop (𝓝 C) := by
    have hu := (Mertens.log_grows.const_div_atTop 1).const_add C
    rw [add_zero] at hu
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
    · filter_upwards [hl] with x hx
      exact (le_div_iff₀ hx).mpr (Nat.le_ceil _)
    · filter_upwards [hl] with x hx
      apply (div_le_iff₀ hx).mpr
      rw [add_mul,div_mul_cancel₀ _ hx.ne']
      exact (Nat.ceil_lt_add_one (mul_pos hC hx).le).le
  constructor
  · filter_upwards [hl] with x hx
    exact Nat.ceil_pos.mpr (mul_pos hC hx)
  · have hs := ht.mul (scale_zero 1)
    rw [mul_zero] at hs
    refine hs.congr' ?_
    filter_upwards [hl] with x hx
    simp only [Pi.mul_apply,scale,pow_one,← mul_div_assoc,div_mul_cancel₀ _ hx.ne']
  · simpa only [one_div,inv_div] using ht.inv₀ hC.ne'

/-- Every C > 1, every fixed 0 < c < 2(1-1/C), and every sufficiently large x. -/
theorem many_log {C c : ℝ} (hC : 1 < C) (hc : 0 < c) (hc' : c < 2*(1-1/C)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ x : ℕ in atTop,
      δ * logWindow C x ≤ ((rich x (logWindow C x) c).card:ℝ) := by
  obtain ⟨b,hb,hb'⟩ := exists_between (show c/2 < 1-1/C by linarith)
  exact ⟨_,div_pos (sq_pos_of_pos (by linarith : 0 < (b-c/2)/2)) moment_pos,
    many (log_window (zero_lt_one.trans hC)) hc.le hb hb'⟩

/-- A concrete choice with half the prime-pair scale and length ⌈2 log x⌉. -/
theorem many_two_log :
    ∀ᶠ x : ℕ in atTop, (⌈2 * log x⌉₊:ℝ) / (256 * momentBound) ≤
      (((Ico 1 ⌈2 * log x⌉₊).filter fun d => Even d ∧
        1/2 * x / (log x)^2 ≤ (tupleCount {0,d} x:ℝ)).card:ℝ) := by
  filter_upwards [many (log_window (C := 2) (by norm_num)) (c := 1/2) (b := 3/8)
    (by norm_num) (by norm_num) (by norm_num)] with x hx
  refine le_trans (le_of_eq ?_) hx
  unfold logWindow
  ring

end
end TupleTransfer.ShortGaps
