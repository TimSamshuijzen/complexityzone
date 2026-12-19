import MeanSquare.PrefixMass

/-! A sufficient gap length with a fixed power term plus an observable
mean-square error term. No distribution hypothesis in this theorem. -/

open Finset Filter Real
noncomputable section
namespace TupleTransfer.MeanSquare

namespace Sliding

def rmsThreshold (x : ℕ) :=
  max (gapThreshold x) (128*(scale 2 x)^20 * prefixRMS (2*x) (scale 2 x))

lemma rms_small : ∀ᶠ N : ℕ in atTop,
    1024*((log N)^2)^68*prefixRMS N ((log N)^2) ≤ N := by
  filter_upwards [theta_power 32 169,log_large 2048,eventually_gt_atTop 0] with N h hg hn
  have hp : 0 < log N := by linarith
  have he : prefixRMS N ((log N)^2) ≤ 2*((log N)^2)^16*(N/(log N)^169) := by
    apply rms_of_uniform hn (by positivity)
    intro t ht q hq hu a _
    have hh := (Nat.cast_le.mpr hu).trans (radius_le ((log N)^2))
    rw [← pow_mul] at hh
    exact h t ht q hq hh a
  apply (mul_le_mul_of_nonneg_left he
    (by positivity : 0 ≤ 1024*((log N)^2)^68)).trans
  field_simp
  linarith

lemma rms_width {x H : ℕ} {D L : ℝ} (hx : 0 < x) (hl : 1 ≤ L) (hd : 0 ≤ D)
    (hu : 1024*L^68*D ≤ (2*x:ℕ)) (hh : 128*L^20*D ≤ H) :
    8 * max (64*L^64) (64*L^16*width x H) * L^4 * D ≤ (2*x:ℕ) := by
  have hL := zero_lt_one.trans_le hl
  have he : 1024*L^20*D ≤ (2*x:ℕ) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hl (by decide : 20 ≤ 68)) (by norm_num : (0:ℝ) ≤ 1024)) hd).trans hu
  have hw : (16:ℝ)*((↑(width x H - 1:ℕ)):ℝ)*H ≤ ((2*x+1:ℕ):ℝ) := by
    exact_mod_cast width_ok x H
  have hm : ((2*x+1:ℕ):ℝ) ≤ 2*((2*x:ℕ):ℝ) := by
    exact_mod_cast (show 2*x+1 ≤ 2*(2*x) by omega)
  have ht := (mul_le_mul_of_nonneg_left hh
    (by positivity : 0 ≤ (16:ℝ)*((↑(width x H - 1:ℕ)):ℝ))).trans (hw.trans hm)
  rw [Nat.cast_sub (show 1 ≤ width x H from Nat.succ_pos _),Nat.cast_one] at ht
  rcases le_total (64*L^64) (64*L^16*width x H) with h|h
  · rw [max_eq_right h]
    linarith only [he,ht]
  rw [max_eq_left h]
  linarith only [hu,Nat.cast_nonneg (α:=ℝ) (2*x)]

theorem start_of_rms :
    ∀ᶠ x : ℕ in atTop, ∀ H : ℕ, rmsThreshold x ≤ H → shortStart x ≤ H := by
  filter_upwards [double_limit.eventually power_room,double_limit.eventually rms_small,
    double_limit.eventually (log_large 1),eventually_gt_atTop 0] with x h hs hg hx
  intro H hh
  obtain ⟨hl,hd⟩ := max_le_iff.mp hh
  let L := scale 2 x
  let B := max (64*L^64) (64*L^16*width x H)
  have hL : 100 ≤ L := h.1.log_le
  have h1 : 1 ≤ L := by linarith
  have hn : 0 < 2*x := by omega
  have hp : 0 < H := by
    have hu : 0 < gapThreshold x := by
      change 0 < 16*L^16*twoThirds (2*x)
      unfold twoThirds
      positivity
    exact_mod_cast hu.trans_le hl
  have hb : B ≤ cubeScale (2*x) := max_le h.1.size (threshold_width hx h.2 hl)
  have hr : Room (2*x) L B := by
    refine ⟨hL,le_max_left _ _,le_trans ?_ h.1.cube⟩
    exact pow_le_pow_left₀ (by unfold B;positivity) hb _
  have hb' : 0 < B := by linarith [hr.large]
  have hw : 8*B*L^4*prefixRMS (2*x) L ≤ (2*x:ℕ) :=
    rms_width hx h1 (rms_nonneg _ _) hs hd
  have hy : 4*L^4*prefixRMS (2*x) L ≤ spanLength (2*x) B := by
    have ht := (div_le_iff₀ hb').mp hr.length.2.2.2
    apply (mul_le_mul_iff_right₀ hb').mp
    linarith only [hw,ht]
  have ha := ShortMean.of_interior hn hg rfl hr rfl (interior_of_rms hn h1 hy)
  have he : width x H ≤ x := by
    rw [width,← Nat.lt_iff_add_one_le,Nat.div_lt_iff_lt_mul (by positivity)]
    have := Nat.mul_le_mul_left x (show 16 ≤ 16*H by omega)
    omega
  exact start_of_quiet hp (Nat.succ_pos _) he
    (quiet_of_room hx (Nat.succ_pos _) hr (le_max_right _ _) ha) le_rfl

end Sliding

open Sliding

theorem real_band_rms :
    ∀ᶠ x : ℕ in atTop, ∀ H : ℕ, rmsThreshold x ≤ H → RealBandBound x H := by
  filter_upwards [start_of_rms,real_band_adaptive] with x h hr
  exact fun H hh => hr H (h H hh)

end TupleTransfer.MeanSquare
