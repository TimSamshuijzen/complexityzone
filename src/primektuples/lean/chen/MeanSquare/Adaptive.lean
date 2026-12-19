import MeanSquare.SignedBands

/-! A single range with a lower endpoint below every fixed inverse-log
multiple of x. The comparison is an asymptotic one, with no specified
power saving in x. -/

open BitstringSieve Topology
open Finset Filter Real
noncomputable section
namespace TupleTransfer.MeanSquare

lemma start_pos (x : ℕ) : 0 < shortStart x := Nat.succ_pos _
lemma progression_pos (x : ℕ) : 0 < progressionStart x := Nat.succ_pos _

lemma progression_small (A : ℕ) :
    ∀ᶠ x : ℕ in atTop, progressionStart x * (log x)^A ≤ (x:ℝ) := by
  filter_upwards [double_limit.eventually (level_grows (A+1)),log_large 4,
    eventually_gt_atTop 0] with x hl hg hx
  let k := levelAt (2*x)
  let J := k^7
  have ht : log x ≤ log (2*x:ℕ) := log_le_log (by positivity)
    (by exact_mod_cast (show x ≤ 2*x by omega))
  have hk : 2 ≤ (k:ℝ) := (show 2 ≤ log (2*x:ℕ) by linarith).trans
    ((le_self_pow₀ (by linarith) (Nat.succ_ne_zero A)).trans hl)
  have he : J ≤ x := width_room (level_spec _) hk
  have hp : J ≤ 16*J := by omega
  have hu : progressionStart x * J ≤ 4*x := by
    change ((2*x+1)/(16*J)+1)*J ≤ _
    rw [Nat.succ_mul]
    have := (Nat.mul_le_mul_left ((2*x+1)/(16*J)) hp).trans (Nat.div_mul_le_self (2*x+1) (16*J))
    omega
  have hv : 4*(log x)^A ≤ (J:ℝ) := by
    calc
      _ ≤ log x*(log x)^A := mul_le_mul_of_nonneg_right hg (by positivity)
      _ = (log x)^(A+1) := (pow_succ' _ _).symm
      _ ≤ (log (2*x:ℕ))^(A+1) := pow_le_pow_left₀ (by linarith) ht _
      _ ≤ k := hl
      _ ≤ J := by exact_mod_cast Nat.le_self_pow (by decide : 7 ≠ 0) k
  have hh : (progressionStart x:ℝ)*J ≤ 4*x := by exact_mod_cast hu
  linarith only [hh,mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (progressionStart x))]

theorem progressionStart_limit (A : ℕ) :
    Tendsto (fun x : ℕ => progressionStart x * (log x)^A / (x:ℝ)) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (log_limit.const_div_atTop 1)
  · filter_upwards [log_large 1] with x h
    positivity
  filter_upwards [progression_small (A+1),log_large 1,eventually_gt_atTop 0] with x h hl hx
  rw [div_le_div_iff₀ (by positivity) (by linarith)]
  rw [pow_succ,← mul_assoc] at h
  simpa only [one_mul] using h

theorem shortStart_limit (A : ℕ) :
    Tendsto (fun x : ℕ => shortStart x * (log x)^A / (x:ℝ)) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (progressionStart_limit A)
  · filter_upwards [log_large 1] with x h
    positivity
  filter_upwards [starts_ordered,log_large 1] with x h hl
  gcongr

lemma adaptive_nonempty : ∀ᶠ x : ℕ in atTop, shortStart x ≤ x := by
  filter_upwards [starts_ordered,progression_small 0] with x h1 h2
  simp only [pow_zero,mul_one,Nat.cast_le] at h2
  exact h1.trans h2

theorem count_adaptive :
    ∀ᶠ x : ℕ in atTop, ∀ H : ℕ, shortStart x ≤ H → H ≤ x →
      RMS H (fun h => scaled x h - series h) (allowance x) := by
  filter_upwards [real_band_adaptive,count_of_real_band] with x hr hc
  exact fun H h hx => hc H ((start_pos x).trans_le h) hx (hr H h)

theorem mean_square_adaptive (H : ℕ → ℕ)
    (hH : ∀ᶠ x in atTop, shortStart x ≤ H x ∧ H x ≤ x) :
    Tendsto (fun x : ℕ =>
      (∑ h ∈ Icc 1 (H x),
        ((tupleCount {0,h} x:ℝ)*(log x)^2/x - singularSeries {0,h})^2) / (H x:ℝ))
      atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_
    (show Tendsto (fun x => allowance x ^ 2) atTop (𝓝 0) by simpa using allowance_limit.pow 2)
  filter_upwards [count_adaptive,hH,eventually_gt_atTop 0] with x hx hh h
  have hp : (0:ℝ) < H x := by exact_mod_cast (start_pos x).trans_le hh.1
  exact (div_le_iff₀' hp).mpr (hx _ hh.1 hh.2).le

theorem relative_mean_square_adaptive (H : ℕ → ℕ)
    (hH : ∀ᶠ x in atTop, shortStart x ≤ H x ∧ H x ≤ x) :
    Tendsto (fun x : ℕ =>
      (∑ h ∈ evenGaps (H x), ((tupleCount {0,h} x:ℝ)*(log x)^2/x /
        singularSeries {0,h} - 1)^2) / (#(evenGaps (H x)):ℝ)) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_
    (show Tendsto (fun x => 3*(allowance x/series 2)^2) atTop (𝓝 0) by
      simpa using ((allowance_limit.div_const (series 2)).pow 2).const_mul 3)
  filter_upwards [count_adaptive,hH] with x hx hh
  exact relative_bound (hx _ hh.1 hh.2)

/-- The constant and threshold are independent of H. -/
theorem relative_rate_adaptive :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop, ∀ H : ℕ, shortStart x ≤ H → H ≤ x →
      (∑ h ∈ evenGaps H, ((tupleCount {0,h} x:ℝ)*(log x)^2/x /
        singularSeries {0,h} - 1)^2) / (#(evenGaps H):ℝ) ≤ C*(log (log x)/log x)^2 := by
  obtain ⟨C,hc,ht⟩ := allowance_rate
  have hs := twin_pos
  refine ⟨3*(C/series 2)^2,by positivity,?_⟩
  filter_upwards [count_adaptive,ht] with x hx hu
  intro H hh hl
  have he := hx H hh hl
  apply (relative_bound he).trans
  have hn := he.nn
  calc
    _ ≤ 3*(C*(log (log x)/log x)/series 2)^2 := by gcongr
    _ = _ := by ring

end TupleTransfer.MeanSquare
