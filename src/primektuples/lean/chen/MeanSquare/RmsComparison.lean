import MeanSquare.RmsRange

/-! The cutoff obtained from quadratic progression data eventually
also qualifies at the unconditional width k^43. -/

open Finset Filter Real
noncomputable section
namespace TupleTransfer.MeanSquare

open Sliding

theorem rms_of_checks {x k : ℕ} (hx : 0 < x) (hc : Checks (2*x) k)
    (hl : 1 ≤ scale 2 x) (hk : 4096*(scale 2 x)^36 ≤ k) :
    rmsThreshold x ≤ firstLength x (k^43) := by
  let L := scale 2 x
  let N := 2*x
  let B := cubeScale N
  let H := firstLength x (k^43)
  have hn : 0 < N := by unfold N;omega
  have hp := zero_lt_one.trans_le hl
  have h1 : 4096 ≤ (k:ℝ) := (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ hl)).trans hk
  have h2 : 1 ≤ (k:ℝ) := by linarith
  have h3 : 0 < k := by exact_mod_cast zero_lt_one.trans_le h2
  have h4 : L ≤ k := (le_self_pow₀ hl (by decide : 36 ≠ 0)).trans
    (by linarith [one_le_pow₀ (n:=36) hl])
  have he : (N:ℝ) ≤ H*(16*(k:ℝ)^43) := by
    have hu : N+1 < H*(16*k^43) := (Nat.div_lt_iff_lt_mul (by positivity)).mp
      (Nat.lt_succ_self _)
    exact_mod_cast (show N ≤ H*(16*k^43) by omega)
  have hb : (k:ℝ)^44 ≤ B := by
    apply le_of_pow_le_pow_left₀ (n:=3) (by decide) (by unfold B cubeScale;positivity)
    rw [← pow_mul,cube_eq]
    exact_mod_cast hc.1
  apply max_le
  · have hs : 256*L^16 ≤ (k:ℝ) := le_trans
      (mul_le_mul (by norm_num : (256:ℝ) ≤ 4096)
        (pow_le_pow_right₀ hl (by decide : 16 ≤ 36)) (by positivity) (by norm_num)) hk
    apply (mul_le_mul_iff_left₀ (show 0 < 16*(k:ℝ)^43 by positivity)).mp
    apply le_trans _ he
    rw [gapThreshold,← square_eq]
    calc
      _ = 256*L^16*k^43*B^2 := by unfold L B N;ring
      _ ≤ (k:ℝ)*k^43*B^2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hs (by positivity)) (sq_nonneg _)
      _ ≤ B*B^2 := by rw [← pow_succ'];gcongr
      _ = (N:ℝ) := by rw [← pow_succ',cube_eq]
  have hr : prefixRMS N L ≤ 2*L^16*(N/(k:ℝ)^100) := by
    apply rms_of_uniform hn (by positivity)
    intro t ht q hq hu a ha
    have hh := ((Nat.cast_le.mpr hu).trans (radius_le L)).trans
      (pow_le_pow_left₀ (by unfold L;linarith) h4 16)
    exact hc.2 t ht q hq (by exact_mod_cast hh) a ha
  have hd : 4096*L^36 ≤ (k:ℝ)^57 := hk.trans (le_self_pow₀ h2 (by decide))
  refine (mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 128*L^20)).trans ?_
  apply (mul_le_mul_iff_left₀ (show 0 < 16*(k:ℝ)^43 by positivity)).mp
  apply le_trans _ he
  field_simp
  linarith only [hd]

theorem rms_ordered :
    ∀ᶠ x : ℕ in atTop, shortStart x ≤ ⌈rmsThreshold x⌉₊ ∧ ⌈rmsThreshold x⌉₊ ≤ wideStart x := by
  filter_upwards [start_of_rms,eventually_gt_atTop 0,
    double_limit.eventually (log_large 4096),double_limit.eventually (level_grows 73)]
    with x h hx hl hk
  refine ⟨h _ (Nat.le_ceil _),Nat.ceil_le.mpr (rms_of_checks hx (level_spec _) ?_ ?_)⟩
  · unfold scale;nlinarith
  unfold scale
  rw [← pow_mul]
  exact (mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ (log (2*x:ℕ))^(2*36))).trans
    (by rw [← pow_succ'];exact hk)

end TupleTransfer.MeanSquare
