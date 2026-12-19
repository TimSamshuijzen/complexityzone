import MeanSquare.PowerScale
import MeanSquare.WideLevel

/-! The off-arc statement is unconditional. The full fixed-power range
uses one short-interval hypothesis at length floor(N^(2/3)). -/

open BitstringSieve Topology
open Finset Filter Real
noncomputable section
namespace TupleTransfer.MeanSquare

open Sliding Spacing

def powerMean (N : ℕ) := ShortMean N ⌊twoThirds N⌋₊ ((log N)^2)

theorem power_off_arc :
    ∀ᶠ N : ℕ in atTop, ∀ J j : ℕ, 0 < J →
      64*((log N)^2)^16*J ≤ cubeScale N →
      (∀ r, ¬near (N+1) N J j (((log N)^2)^16) (cubeScale N/64) r) →
      localEnergy (N+1) N J j (residual ((log N)^2)) ≤
        (N:ℝ)^2/(4*((log N)^2)^4) := by
  filter_upwards [power_room,eventually_gt_atTop 0] with N h hn
  obtain ⟨hu,hs,hN⟩ := h.1.spacing
  intro J j hj he ho
  exact off_arc hn (by omega) (by omega) hj h.1.log_le rfl hu
    (by linarith only [he]) hs hN ho

/-- A failing band locates a unique rational at which the short test fails. -/
theorem power_obstruction :
    ∀ᶠ N : ℕ in atTop, ∀ J j : ℕ, 0 < J →
      64*((log N)^2)^16*J ≤ cubeScale N →
      (N:ℝ)^2/(4*((log N)^2)^4) < localEnergy (N+1) N J j (residual ((log N)^2)) →
      ∃! r : ℚ, near (N+1) N J j (((log N)^2)^16) (cubeScale N/64) r ∧
        ¬MeanAt N ⌊twoThirds N⌋₊ ((log N)^2) r := by
  filter_upwards [power_room,eventually_gt_atTop 0] with N h hn
  obtain ⟨hu,hs,hN⟩ := h.1.spacing
  obtain ⟨hy,ht,hY,_⟩ := h.1.length
  rw [span_eq hn] at hy ht hY
  intro J j hj he hf
  let L := (log N)^2
  let P := cubeScale N/64
  have hp : L^16*J ≤ P := by unfold L P;linarith only [he]
  have hb : ∃ r : ℚ, near (N+1) N J j (L^16) P r ∧ ¬MeanAt N ⌊twoThirds N⌋₊ L r := by
    by_contra! hno
    exact hf.not_ge (local_of_resonance hn hj h.1.log_le rfl hu hp hs hN hy ht hY hno)
  obtain ⟨r,hr,hf'⟩ := hb
  have hL : 1 ≤ L := by unfold L;linarith [h.1.log_le]
  have hJ := (le_mul_of_one_le_left (Nat.cast_nonneg J) (one_le_pow₀ hL)).trans hp
  have he' : L^16 ≤ P := (pow_le_pow_right₀ hL (by decide : 16 ≤ 64)).trans hu
  refine ⟨r,⟨hr,hf'⟩,fun s h' => ?_⟩
  exact Spacing.unique hn (Nat.le_succ _) hJ hs
    ⟨h'.1.1.trans he',h'.1.2⟩ ⟨hr.1.trans he',hr.2⟩

theorem start_of_power_mean :
    ∀ᶠ x : ℕ in atTop, powerMean (2*x) → ∀ H : ℕ, gapThreshold x ≤ H → shortStart x ≤ H := by
  filter_upwards [double_limit.eventually power_room,eventually_gt_atTop 0] with x h hx
  intro ha H hh
  have hn : 0 < 2*x := by omega
  have hg : 0 < scale 2 x := by unfold scale;linarith [h.1.log_le]
  have ht : 0 < twoThirds (2*x) := by unfold twoThirds;positivity
  have hp : 0 < H := by
    exact_mod_cast (lt_of_lt_of_le (by unfold gapThreshold;positivity : 0 < gapThreshold x) hh)
  have he : width x H ≤ x := by
    rw [width,← Nat.lt_iff_add_one_le,Nat.div_lt_iff_lt_mul (by positivity)]
    have := Nat.mul_le_mul_left x (show 16 ≤ 16*H by omega)
    omega
  have hw := threshold_width hx h.2 hh
  have hm : ShortMean (2*x) (spanLength (2*x) (cubeScale (2*x))) (scale 2 x) := by
    rw [span_eq hn]; exact ha
  exact start_of_quiet hp (Nat.succ_pos _) he (quiet_of_room hx (Nat.succ_pos _) h.1 hw hm) le_rfl

theorem real_band_two_thirds :
    ∀ᶠ x : ℕ in atTop, powerMean (2*x) → ∀ H : ℕ, gapThreshold x ≤ H → RealBandBound x H := by
  filter_upwards [start_of_power_mean,real_band_adaptive] with x h hr
  exact fun ha H hh => hr H (h ha H hh)

theorem real_band_three_quarters :
    ∀ᶠ x : ℕ in atTop, powerMean (2*x) →
      ∀ H : ℕ, (x:ℝ)^(3/4:ℝ) ≤ H → RealBandBound x H := by
  filter_upwards [real_band_two_thirds,threshold_le] with x h ht
  exact fun ha H hh => h ha H (ht.trans hh)

theorem mean_square_of_power_mean (h : ∀ᶠ N in atTop, powerMean N) (H : ℕ → ℕ)
    (hH : ∀ᶠ x in atTop, gapThreshold x ≤ H x ∧ H x ≤ x) :
    Tendsto (fun x : ℕ =>
      (∑ h ∈ Icc 1 (H x),
        ((tupleCount {0,h} x:ℝ)*(log x)^2/x - singularSeries {0,h})^2) / (H x:ℝ))
      atTop (𝓝 0) := by
  apply mean_square_adaptive
  filter_upwards [start_of_power_mean,double_limit.eventually h,hH] with x hs ht hx
  exact ⟨hs ht _ hx.1,hx.2⟩

end TupleTransfer.MeanSquare
