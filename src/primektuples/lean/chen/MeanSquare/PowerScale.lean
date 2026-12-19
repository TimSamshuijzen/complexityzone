import MeanSquare.MeanScale

/-! Explicit powers for the separation and averaging scales. -/

open Finset Filter Real
noncomputable section
namespace TupleTransfer.MeanSquare

namespace Sliding

def cubeScale (N : ℕ) := (N:ℝ)^(1/3:ℝ)
def twoThirds (N : ℕ) := (N:ℝ)^(2/3:ℝ)
def gapThreshold (x : ℕ) := 16*(scale 2 x)^16*twoThirds (2*x)

variable {N x H : ℕ}

lemma cube_eq (N : ℕ) : cubeScale N ^ 3 = N := by
  rw [cubeScale,← Real.rpow_mul_natCast (by positivity)]
  norm_num

lemma square_eq (N : ℕ) : cubeScale N ^ 2 = twoThirds N := by
  rw [cubeScale,twoThirds,← Real.rpow_mul_natCast (by positivity)]
  norm_num

lemma span_eq (hn : 0 < N) : spanLength N (cubeScale N) = ⌊twoThirds N⌋₊ := by
  have hp : 0 < cubeScale N := by unfold cubeScale; positivity
  have ht : (N:ℝ)/cubeScale N = twoThirds N := by
    rw [div_eq_iff hp.ne',← square_eq,← pow_succ,cube_eq]
  rw [spanLength,ht]

lemma twelfth_large :
    ∀ᶠ N : ℕ in atTop, 128*((log N)^2)^64 ≤ (N:ℝ)^(1/12:ℝ) := by
  have ht := (isLittleO_log_rpow_rpow_atTop (128:ℕ)
    (show (0:ℝ) < 1/12 by norm_num)).def (inv_pos.mpr (by norm_num : (0:ℝ) < 128))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually ht] with N hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _),Real.rpow_natCast] at hn
  rw [← pow_mul]
  exact (le_inv_mul_iff₀ (by norm_num : (0:ℝ) < 128)).mp ((le_abs_self _).trans hn)

lemma power_room :
    ∀ᶠ N : ℕ in atTop, Room N ((log N)^2) (cubeScale N) ∧
      128*((log N)^2)^16 ≤ cubeScale N := by
  filter_upwards [twelfth_large,log_large 10,eventually_ge_atTop 1] with N ht hl hn
  have hh : 100 ≤ (log N)^2 := by nlinarith
  have he : 128*((log N)^2)^64 ≤ cubeScale N := ht.trans
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num : (1:ℝ)/12 ≤ 1/3))
  exact ⟨⟨hh,by linarith [show 0 ≤ ((log N)^2)^64 by positivity],(cube_eq N).le⟩,
    le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by linarith : 1 ≤ (log N)^2) (by decide : 16 ≤ 64)) (by norm_num)) he⟩

lemma threshold_le :
    ∀ᶠ x : ℕ in atTop, gapThreshold x ≤ (x:ℝ)^(3/4:ℝ) := by
  filter_upwards [double_limit.eventually twelfth_large,
    double_limit.eventually (log_large 1),eventually_gt_atTop 0] with x ht hl hx
  let N := 2*x
  have he : 32*((log N)^2)^16 ≤ (N:ℝ)^(1/12:ℝ) :=
    le_trans (mul_le_mul (by norm_num : (32:ℝ) ≤ 128) (pow_le_pow_right₀
      (one_le_pow₀ hl) (by decide : 16 ≤ 64)) (by positivity) (by norm_num)) ht
  have hu : (2:ℝ)^(3/4:ℝ) ≤ 2 := Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)
  rw [gapThreshold,scale,twoThirds]
  apply (mul_le_mul_iff_right₀ (by norm_num : (0:ℝ) < 2)).mp
  calc
    _ = 32*((log N)^2)^16*(N:ℝ)^(2/3:ℝ) := by unfold N;ring
    _ ≤ (N:ℝ)^(1/12:ℝ)*(N:ℝ)^(2/3:ℝ) := by gcongr
    _ = (N:ℝ)^(3/4:ℝ) := by
      rw [← Real.rpow_add (by positivity),show (1:ℝ)/12+2/3=3/4 by norm_num]
    _ ≤ 2*(x:ℝ)^(3/4:ℝ) := by
      unfold N
      rw [Nat.cast_mul,Nat.cast_ofNat,Real.mul_rpow (by norm_num) (by positivity)]
      gcongr

lemma threshold_width (hx : 0 < x) (hb : 128*(scale 2 x)^16 ≤ cubeScale (2*x))
    (hh : gapThreshold x ≤ H) : 64*(scale 2 x)^16*width x H ≤ cubeScale (2*x) := by
  let B := cubeScale (2*x)
  let A := (scale 2 x)^16
  have hp : 0 < B := by unfold B cubeScale;positivity
  have hA : 0 ≤ A := by unfold A;positivity
  have hM : ((2*x+1:ℕ):ℝ) ≤ 2*((2*x:ℕ):ℝ) := by
    exact_mod_cast (show 2*x+1 ≤ 2*(2*x) by omega)
  rw [gapThreshold,← square_eq] at hh
  have hw : (16:ℝ)*((↑(width x H - 1:ℕ)):ℝ)*H ≤ ((2*x+1:ℕ):ℝ) := by
    exact_mod_cast width_ok x H
  have ht := (mul_le_mul_of_nonneg_left hh
    (by positivity : 0 ≤ (16:ℝ)*((↑(width x H - 1:ℕ)):ℝ))).trans (hw.trans hM)
  rw [← cube_eq (2*x)] at ht
  have he : 128*A*((↑(width x H - 1:ℕ)):ℝ) ≤ B := by
    apply (mul_le_mul_iff_left₀ (show 0 < B^2 by positivity)).mp
    unfold B A
    linarith only [ht]
  rw [Nat.cast_sub (show 1 ≤ width x H from Nat.succ_pos _),Nat.cast_one] at he
  change 128*A ≤ B at hb
  change 64*A*width x H ≤ B
  linarith

end Sliding

end TupleTransfer.MeanSquare
