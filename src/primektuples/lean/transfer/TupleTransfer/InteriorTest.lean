import TupleTransfer.Interior

/-!
# A fixed-power criterion on the interior trial primes

Every exponent and every threshold in a given estimate is fixed
before x increases. The discarded upper interval uses less than
half the logarithmic saving.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower

noncomputable section

variable {H : Finset ℕ} {K d : ℝ}
variable {α : ℝ} {z : ℕ → ℕ}

theorem Start.interior_bounds (s : Start H z α K d) :
    ∀ᶠ j : ℕ in atTop, ∀ᶠ x in atTop,
      z x ≤ inside H.card j x ∧ inside H.card j x ≤ nearRoot x ∧
      ∀ A : ℝ, H.card * exceptionalMass H x (inside H.card j x) (nearRoot x) A ≤ 2 * reserve j := by
  filter_upwards [eventually_ge_atTop 3,(lastPower_limit H.card).eventually_const_lt s.early]
    with j hj ha
  have hp := s.ap.trans ha
  have hw : LogDepth (inside H.card j) (lastPower H.card j) :=
    powerCut_depth tendsto_const_nhds hp
  have he := log_ratio_at s.adm hw hp
  rw [reserve_eq s.adm s.dim j] at he
  have hg := reserve_pos hj
  obtain ⟨b,hb,hb'⟩ := exists_between ha
  have hz := s.depth
  have hh := before_near hw hp (lastPower_lt s.dim hj)
  unfold LogDepth at hz hw
  filter_upwards [s.segments,hh,he.eventually_le_const (by linarith : reserve j < 2 * reserve j),
    hz.eventually_lt_const hb,hw.eventually_const_lt hb',
    (s.depth.grows s.ap).eventually (eventually_gt_atTop 0),
    (powerCut_depth (a := fun _ => lastPower H.card j) tendsto_const_nhds hp |>.grows hp).eventually
      (eventually_gt_atTop 0),Mertens.log_grows.eventually_gt_atTop 0]
    with x seg hx hh' hx₁ hx₂ h₁ h₂ hl
  have hl' := (div_lt_div_iff_of_pos_right hl).mp (hx₁.trans hx₂)
  have ho : z x ≤ inside H.card j x := Nat.cast_le (α := ℝ) |>.mp
    ((log_le_log_iff (Nat.cast_pos.mpr h₁) (Nat.cast_pos.mpr h₂)).mp hl'.le)
  exact ⟨ho,hx,fun A => ((seg.restrict ho hx).2.mass_le A).trans hh'⟩

def InteriorEstimate (H : Finset ℕ) (z : ℕ → ℕ) : Prop :=
  ∀ᶠ j : ℕ in atTop, ∀ᶠ x in atTop,
    (j:ℝ) * H.card * exceptionalMass H x (z x) (inside H.card j x) j ≤
      1 - 1 / log ((j:ℝ)-1)

theorem Start.positive_iff_interior (s : Start H z α K d) :
    PositiveLiminf H ↔ InteriorEstimate H z := by
  constructor
  · intro h
    obtain ⟨a,ha,hh⟩ := s.empty_eventually h
    filter_upwards [s.interior_bounds,log_prev_grows.eventually_gt_atTop 1,
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop a] with j hb hj hj'
    filter_upwards [hh,hb] with x hx hx'
    have he := hx j hj'
    rw [split_mass hx'.1 hx'.2.1] at he
    have hz : exceptionalMass H x (z x) (inside H.card j x) j = 0 := by
      linarith only [he,mass_nn H x (z x) (inside H.card j x) j,
        mass_nn H x (inside H.card j x) (nearRoot x) j]
    rw [hz,mul_zero]
    exact sub_nonneg.mpr ((div_le_one (zero_lt_one.trans hj)).mpr hj.le)
  intro h
  apply s.of_critical (by norm_num : (0:ℝ) < 1/2)
  filter_upwards [s.interior_bounds,h,eventually_ge_atTop 3] with j hb hj hj'
  have hp : (0:ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have he : (j:ℝ) * (2 * reserve j) = (1/2) / log ((j:ℝ)-1) := by
    have hg : (3:ℝ) ≤ j := by exact_mod_cast hj'
    have hlog := log_pos (show 1 < (j:ℝ)-1 by linarith)
    unfold reserve
    field_simp
    ring
  filter_upwards [hb,hj] with x hx hl
  rw [split_mass hx.1 hx.2.1]
  have hs := mul_le_mul_of_nonneg_left (hx.2.2 (j:ℝ)) hp.le
  rw [he] at hs
  rw [show (1/2:ℝ) / log ((j:ℝ)-1) = (1 / log ((j:ℝ)-1))/2 by ring] at hs ⊢
  linarith only [hl,hs]

theorem pair_interior_iff (ha : Admissible H) (hk : H.card = 2) :
    PositiveLiminf H ↔ InteriorEstimate H inset :=
  (pair_inset ha hk).positive_iff_interior

theorem tuples_interior_iff (ha : Admissible H) (hd : 0 < H.card) :
    PositiveLiminf H ↔ InteriorEstimate H (early H) :=
  (general_start ha hd).positive_iff_interior

theorem twins_of_interior (h : InteriorEstimate {0,2} inset) :
    InfinitelyManyPrimeTuples {0,2} :=
  ((pair_interior_iff twins_admissible (by decide)).mpr h).infinite

end
end TupleTransfer.Lower
