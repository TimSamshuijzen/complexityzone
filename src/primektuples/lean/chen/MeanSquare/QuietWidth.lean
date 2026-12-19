import MeanSquare.Isolate
import MeanSquare.ProgressionLevel

/-! A finite criterion for shorter averaging. Use the largest width
allowed by the local Fourier mass. The progression tests give a
separate lower bound on that width using only one-prime counts. -/

open Finset Filter Real
noncomputable section
namespace TupleTransfer.MeanSquare

open scoped Classical

def quietWidth (x : ℕ) := Nat.findGreatest (Quiet x) x
def firstLength (x J : ℕ) := (2*x+1)/(16*J) + 1
def shortStart (x : ℕ) := firstLength x (quietWidth x)
def progressionStart (x : ℕ) := firstLength x (levelAt (2*x)^7)

variable {x H J k : ℕ}

lemma quietWidth_spec (x : ℕ) : Quiet x (quietWidth x) := by
  apply Nat.findGreatest_spec (P:=Quiet x) (Nat.zero_le x)
  intro j _
  simp [localEnergy]
  positivity

lemma quietWidth_le (x : ℕ) : quietWidth x ≤ x := Nat.findGreatest_le _

lemma widths_iff (hh : 0 < H) (hj : 0 < J) :
    width x H ≤ J ↔ firstLength x J ≤ H := by
  rw [width,firstLength,← Nat.lt_iff_add_one_le,← Nat.lt_iff_add_one_le,
    Nat.div_lt_iff_lt_mul (by positivity),Nat.div_lt_iff_lt_mul (by positivity)]
  rw [show J*(16*H) = H*(16*J) by ring]

lemma width_room (hc : Checks (2*x) k) (hk : 2 ≤ (k:ℝ)) : k^7 ≤ x := by
  have hp : 2 ≤ k := by exact_mod_cast hk
  have h : 2*k^7 ≤ 2*x :=
    (Nat.mul_le_mul_right _ hp).trans (by
      rw [← pow_succ']
      exact (Nat.pow_le_pow_right (by omega) (by decide : 8 ≤ 132)).trans hc.1)
  omega

/-- At the fixed model L = log²(2x), the local spectral test follows
from one finite progression test at any sufficiently large scale k. -/
theorem quiet_of_checks (hx : 0 < x) (hg : 20 ≤ log (2*x:ℕ))
    (hc : Checks (2*x) k) (hu : (log (2*x:ℕ))^16 ≤ k) : Quiet x (k^7) := by
  let L := scale 2 x
  have hl : 200 ≤ L := by unfold L scale;nlinarith
  have hp : 0 < L := by linarith
  have h1 : 1 ≤ L := by linarith
  have h2 : L^8 ≤ k := by unfold L scale; rw [← pow_mul];exact hu
  have h3 := (le_self_pow₀ h1 (by decide : 8 ≠ 0)).trans h2
  have h4 : 2 ≤ (k:ℝ) := by linarith
  have h5 : log (2*x:ℕ) ≤ k := (le_self_pow₀ (by linarith) (by decide : 16 ≠ 0)).trans hu
  have hr : (k:ℝ)^132 ≤ ↑(2*x:ℕ) := by exact_mod_cast hc.1
  have hn : 0 < 2*x := by omega
  intro j _
  have he := residual_local_energy hn (Nat.lt_succ_self _)
    (show (↑(k^7:ℕ):ℝ) ≤ (k:ℝ)^7 by norm_cast) h1 h4 h3 hr (hc.uniform hn h4 h5) j
  refine he.trans ?_
  have hi : (↑(2*x+1:ℕ):ℝ) ≤ 3*x := by exact_mod_cast (show 2*x+1 ≤ 3*x by omega)
  change _ ≤ (x:ℝ)^2/L^4
  calc
    _ ≤ 8*(3*x)*((↑(2*x:ℕ):ℝ)/L^8) + 2*4001^2*(↑(2*x:ℕ):ℝ)^2/L^8 := by
      exact add_le_add (by gcongr) (div_le_div_of_nonneg_left (by positivity) (by positivity) h2)
    _ = (48+8*4001^2)*(x:ℝ)^2/L^8 := by push_cast; ring
    _ ≤ _ := by
      have hb : 48+8*4001^2 ≤ L^4 :=
        (show (48:ℝ)+8*4001^2 ≤ 200^4 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hl _)
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hb (sq_nonneg _))
        (by positivity : 0 ≤ L^8)).trans_eq (by field_simp)

lemma certified_width (hx : 0 < x) (hg : 20 ≤ log (2*x:ℕ))
    (hc : Checks (2*x) k) (hu : (log (2*x:ℕ))^16 ≤ k) : k^7 ≤ quietWidth x := by
  have hk : 2 ≤ (k:ℝ) := (show 2 ≤ log (2*x:ℕ) by linarith).trans
    ((le_self_pow₀ (by linarith) (by decide : 16 ≠ 0)).trans hu)
  exact Nat.le_findGreatest (P:=Quiet x) (width_room hc hk) (quiet_of_checks hx hg hc hu)

theorem real_of_checks (hx : 0 < x) (hl : 1 ≤ log x) (hg : 20 ≤ log (2*x:ℕ))
    (hc : Checks (2*x) k) (hu : (log (2*x:ℕ))^16 ≤ k) (hh : firstLength x (k^7) ≤ H) :
    RealBandBound x H := by
  have hi : 0 < log (2*x:ℕ) := by linarith
  have hk : 0 < k := by exact_mod_cast (show (0:ℝ) < k from (pow_pos hi 16).trans_le hu)
  have hp : 0 < H := lt_of_lt_of_le (Nat.succ_pos _) hh
  exact real_of_quiet hx hl ((quiet_of_checks hx hg hc hu).mono
    ((widths_iff hp (by positivity)).mpr hh))

theorem quietWidth_lower : ∀ᶠ x : ℕ in atTop, levelAt (2*x)^7 ≤ quietWidth x := by
  filter_upwards [eventually_gt_atTop 0,double_limit.eventually (log_large 20),
    double_limit.eventually (level_grows 16)] with x hx h1 h2
  exact certified_width hx h1 (level_spec _) h2

theorem starts_ordered : ∀ᶠ x : ℕ in atTop, shortStart x ≤ progressionStart x := by
  filter_upwards [quietWidth_lower,double_limit.eventually (level_grows 1),
    double_limit.eventually (log_large 1)] with x h h1 h2
  rw [pow_one] at h1
  have hp : 0 < levelAt (2*x) := by exact_mod_cast (zero_lt_one.trans_le (h2.trans h1))
  exact Nat.succ_le_succ (Nat.div_le_div_left (Nat.mul_le_mul_left 16 h) (by positivity))

/-- The window length may be chosen after observing the single-weight data. -/
theorem width_adaptive :
    ∀ᶠ x : ℕ in atTop, ∀ H : ℕ, shortStart x ≤ H → width x H ≤ quietWidth x := by
  filter_upwards [quietWidth_lower,
    double_limit.eventually (level_grows 1),double_limit.eventually (log_large 1)]
    with x h h1 h2
  intro H hh
  rw [pow_one] at h1
  have hp : 0 < levelAt (2*x) := by exact_mod_cast (zero_lt_one.trans_le (h2.trans h1))
  have hw : 0 < quietWidth x := lt_of_lt_of_le (by positivity) h
  have hH : 0 < H := lt_of_lt_of_le (Nat.succ_pos _) hh
  exact (widths_iff hH hw).mpr hh

end TupleTransfer.MeanSquare
