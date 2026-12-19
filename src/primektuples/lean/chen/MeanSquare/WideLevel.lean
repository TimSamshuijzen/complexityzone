import MeanSquare.MeanScale

/-! A larger unconditional width from the same finite progression data.
Only moduli up to log^32 N are used in this application of the test. -/

open Finset Filter Real
noncomputable section
namespace TupleTransfer.MeanSquare

open Sliding
open scoped Classical

variable {N x k H : ℕ} {L : ℝ}

theorem Checks.shortMean (hc : Checks N k) (hn : 0 < N) (hl : 100 ≤ L)
    (hk : 64*L^64 ≤ k) : ShortMean N (spanLength N ((k:ℝ)^44)) L := by
  have hL : 1 ≤ L := by linarith
  have hk' : 64 ≤ (k:ℝ) := (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ hL)).trans hk
  have h1 : 1 ≤ (k:ℝ) := by linarith
  have hLk : L ≤ k := (le_self_pow₀ hL (by decide : 64 ≠ 0)).trans
    (by linarith [one_le_pow₀ (n:=64) hL])
  have hr : Room N L ((k:ℝ)^44) := by
    refine ⟨hl,hk.trans (le_self_pow₀ h1 (by decide)),?_⟩
    rw [← pow_mul]
    exact_mod_cast hc.1
  apply mean_of_uniform hn hr
  intro t ht q hq hq' a ha
  have hu : q ≤ k^16 := by
    have := ((Nat.cast_le.mpr hq').trans (radius_le L)).trans
      (pow_le_pow_left₀ (by linarith) hLk 16)
    exact_mod_cast this
  have hd : 8*(k:ℝ)^44*L^20 ≤ (k:ℝ)^100 := by
    calc
      _ ≤ (k:ℝ)*k^44*(k:ℝ)^20 := by gcongr;linarith
      _ = (k:ℝ)^65 := by ring
      _ ≤ _ := pow_le_pow_right₀ h1 (by decide)
  refine (hc.2 t ht q hq hu a ha).trans (div_le_div_of_nonneg_left (by positivity) ?_ hd)
  have : 0 < (k:ℝ) := by linarith
  have : 0 < L := by linarith
  positivity

theorem wide_of_checks (hx : 0 < x) (hl : 100 ≤ scale 2 x)
    (hc : Checks (2*x) k) (hk : 64*(scale 2 x)^64 ≤ k) :
    k^43 ≤ quietWidth x := by
  have hL : 1 ≤ scale 2 x := by linarith
  have hk' : 64 ≤ (k:ℝ) := (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ hL)).trans hk
  have h1 : 1 ≤ (k:ℝ) := by linarith
  have h2 : 2 ≤ k := by exact_mod_cast (show 2 ≤ (k:ℝ) by linarith)
  have h3 : 0 < k := by omega
  have hr : Room (2*x) (scale 2 x) ((k:ℝ)^44) := by
    refine ⟨hl,hk.trans (le_self_pow₀ h1 (by decide)),?_⟩
    rw [← pow_mul]
    exact_mod_cast hc.1
  have hw : 64*(scale 2 x)^16*(↑(k^43:ℕ):ℝ) ≤ (k:ℝ)^44 := by
    rw [Nat.cast_pow,pow_succ' (k:ℝ) 43]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (by decide : 16 ≤ 64))
      (by norm_num)) hk
  have he : 2*k^43 ≤ 2*x := (Nat.mul_le_mul_right _ h2).trans (by
    rw [← pow_succ'];exact (Nat.pow_le_pow_right h3 (by decide : 44 ≤ 132)).trans hc.1)
  exact Nat.le_findGreatest (P:=Quiet x) (by omega : k^43 ≤ x)
    (quiet_of_room hx (by positivity) hr hw (hc.shortMean (by omega) hl hk))

theorem quietWidth_wide : ∀ᶠ x : ℕ in atTop, levelAt (2*x)^43 ≤ quietWidth x := by
  filter_upwards [eventually_gt_atTop 0,double_limit.eventually (log_large 64),
    double_limit.eventually (level_grows 129)] with x hx hl hk
  apply wide_of_checks hx _ (level_spec _)
  · unfold scale
    rw [← pow_mul]
    exact (mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ (log (2*x:ℕ))^(2*64))).trans
      (by rw [← pow_succ'];exact hk)
  unfold scale
  nlinarith

def wideStart (x : ℕ) := firstLength x (levelAt (2*x)^43)

theorem wide_ordered :
    ∀ᶠ x : ℕ in atTop, shortStart x ≤ wideStart x ∧ wideStart x ≤ progressionStart x := by
  filter_upwards [quietWidth_wide,double_limit.eventually (level_grows 0)] with x hw hk
  rw [pow_zero] at hk
  have h : 0 < levelAt (2*x) := by exact_mod_cast zero_lt_one.trans_le hk
  exact ⟨Nat.succ_le_succ (Nat.div_le_div_left (Nat.mul_le_mul_left 16 hw) (by positivity)),
    Nat.succ_le_succ (Nat.div_le_div_left (Nat.mul_le_mul_left 16
      (Nat.pow_le_pow_right h (by decide : 7 ≤ 43))) (by positivity))⟩

theorem real_band_wide :
    ∀ᶠ x : ℕ in atTop, ∀ H : ℕ, wideStart x ≤ H → RealBandBound x H := by
  filter_upwards [wide_ordered,real_band_adaptive] with x h he
  exact fun H hh => he H (h.1.trans hh)

end TupleTransfer.MeanSquare
