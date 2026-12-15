import TupleTransfer.RoughTransfer

/-!
# A quantitative estimate for the remaining sieve loss

Over the primes from z to y each lost factor costs at most k/p.
Bounding the sum of these reciprocals by the weighted error gives a
bound proportional to (log(y/z) + O(1))/log z. This still gives useful
information when the normalized number of survivors tends to zero.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer

noncomputable section

open Mertens

theorem density_drop (H : Finset ℕ) {z y : ℕ} (hzy : z ≤ y) :
    rho H z - rho H y ≤ rho H z * H.card * (mass y - mass z) := by
  induction y, hzy using Nat.le_induction with
  | base => simp
  | succ y hy ih =>
    have step : rho H y - rho H (y+1) ≤ rho H z * H.card * (mass (y+1) - mass y) := by
      have hr (m : ℕ) : rho H m = ∏ p ∈ (m+1).primesBelow, (1 - (nu H p:ℝ)/p) :=
        rho_eq_prod _ _
      rw [hr (y+1),mass,mass,Nat.primesBelow_succ (y+1)]
      split
      · rename_i hp
        have hn : y+1 ∉ (y+1).primesBelow := by simp [Nat.mem_primesBelow]
        rw [prod_insert hn,sum_insert hn,add_sub_cancel_right,← hr]
        have hv : (nu H (y+1):ℝ) ≤ H.card := by exact_mod_cast nu_le_card H (y+1)
        have hw := (weight_bounds hp).1
        have h₁ := mul_le_mul (rho_antitone H hy) hv (Nat.cast_nonneg _) (rho_nonneg _ _)
        have h₂ := mul_le_mul h₁ hw (by positivity)
          (mul_nonneg (rho_nonneg _ _) (Nat.cast_nonneg _))
        exact le_trans (le_of_eq (by ring)) h₂
      rw [← hr,sub_self,sub_self,mul_zero]
    linarith

theorem mass_gap {z y : ℕ} (hzy : z ≤ y) :
    log z * (mass y - mass z) ≤ weighted y - weighted z := by
  have hs : (z+1).primesBelow ⊆ (y+1).primesBelow := by
    intro p hp
    obtain ⟨hl,hh⟩ := Nat.mem_primesBelow.mp hp
    exact Nat.mem_primesBelow.mpr ⟨by omega,hh⟩
  rw [mass,mass,weighted,weighted,← sum_sdiff_eq_sub hs,← sum_sdiff_eq_sub hs,mul_sum]
  apply sum_le_sum
  intro p hp
  obtain ⟨hh,hn⟩ := mem_sdiff.mp hp
  have hpr := (Nat.mem_primesBelow.mp hh).2
  have hlt : z < p := by
    by_contra! h
    exact hn (Nat.mem_primesBelow.mpr ⟨by omega,hpr⟩)
  have he : log z ≤ log p := by
    by_cases h : z = 0
    · simpa only [h,Nat.cast_zero,log_zero] using log_natCast_nonneg p
    exact log_le_log (by positivity) (Nat.cast_le.mpr hlt.le)
  exact mul_le_mul_of_nonneg_right he (le_trans (by positivity) (weight_bounds hpr).1)

/-- The absolute constant is given by the convergent series in Factorial.lean. -/
def margin (z y : ℕ) := log y - log z + (4 + 2 * allowance)

theorem margin_ge {z y : ℕ} (hz : 1 < z) (hzy : z ≤ y) : 1 ≤ margin z y := by
  unfold margin
  linarith [allowance_nonneg,log_le_log (by positivity : (0:ℝ) < z) (Nat.cast_le.mpr hzy)]

theorem density_loss (H : Finset ℕ) :
    ∀ᶠ z in atTop, ∀ y ≥ z,
      (rho H z - rho H y) * log z ≤ rho H z * H.card * margin z y := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 err_bound
  filter_upwards [eventually_ge_atTop N] with z hz
  intro y hzy
  have hw : weighted y - weighted z ≤ margin z y := by
    have hu := (abs_le.mp (hN y (hz.trans hzy))).2
    have hl := (abs_le.mp (hN z hz)).1
    unfold err at hu hl
    unfold margin
    linarith
  refine (mul_le_mul_of_nonneg_right (density_drop H hzy) (log_natCast_nonneg _)).trans ?_
  rw [mul_assoc (rho H z * _),mul_comm (mass y - mass z)]
  exact mul_le_mul_of_nonneg_left ((mass_gap hzy).trans hw)
    (mul_nonneg (rho_nonneg _ _) (by positivity))

def gain (z x : ℕ) := log z / margin z x.sqrt

theorem gain_bounds {z x : ℕ} (hz : 1 < z) (hu : z ≤ x.sqrt) :
    0 < gain z x ∧ gain z x ≤ log x := by
  have hm := margin_ge hz hu
  have hl := log_pos (by exact_mod_cast hz : (1:ℝ) < z)
  refine ⟨div_pos hl (by linarith),?_⟩
  exact (div_le_self hl.le hm).trans (log_le_log (by positivity)
    (Nat.cast_le.mpr (hu.trans (Nat.sqrt_le_self x))))

theorem cutoff_grows : Tendsto Depth.cutoff atTop atTop := by
  apply tendsto_atTop.2
  intro i
  filter_upwards [eventually_ge_atTop (prm i)] with z hz
  by_contra! h
  exact not_lt_of_ge ((prm_strictMono.monotone (show Depth.cutoff z+1 ≤ i from h)).trans hz)
    (Depth.cutoff_spec _)

theorem quantitative_loss_with {K : ℝ} (hc : 0 ≤ K) (hK : ∀ᶠ i in atTop, ClassUpperAt H K i) :
    ∀ᶠ z in atTop, ∀ x : ℕ, z ≤ x.sqrt →
      (roughCount H z x - (tupleCount H x + (width H + 2:ℕ):ℝ)) * gain z x ≤
        K * H.card * ((x+1:ℝ) * rho H z) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 hK
  filter_upwards [density_loss H,eventually_gt_atTop 1,cutoff_grows.eventually
    (eventually_ge_atTop N)] with z hz h hn
  intro x hx
  have he := rough_loss_with (fun i hi => hN i (hn.trans hi)) hx (le_refl x.sqrt)
  have hu := large_ends H x
  have hb : roughCount H z x - (tupleCount H x + (width H + 2:ℕ):ℝ) ≤
      K * (x+1:ℝ) * (rho H z - rho H x.sqrt) := by linarith only [he,hu]
  refine (mul_le_mul_of_nonneg_right hb (gain_bounds h hx).1.le).trans ?_
  rw [gain,← mul_div_assoc,div_le_iff₀ (lt_of_lt_of_le zero_lt_one (margin_ge h hx))]
  linarith only [mul_le_mul_of_nonneg_left (hz x.sqrt hx)
    (show 0 ≤ K * (x+1:ℝ) by positivity)]

theorem quantitative_loss (hadm : Admissible H) :
    ∀ᶠ z in atTop, ∀ x : ℕ, z ≤ x.sqrt →
      (roughCount H z x - (tupleCount H x + (width H + 2:ℕ):ℝ)) * gain z x ≤
        Depth.upperFactor H * H.card * ((x+1:ℝ) * rho H z) :=
  quantitative_loss_with (zero_le_one.trans (Depth.upperFactor_ge H))
    (Eventually.of_forall (default_upper hadm))

end
end TupleTransfer
