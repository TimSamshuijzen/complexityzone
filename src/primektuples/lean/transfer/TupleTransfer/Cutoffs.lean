import TupleTransfer.Sifted

/-!
# The cost of stopping at a variable power of x

The sieve cutoff can change with x. No monotonicity of that cutoff is
required. First evaluate the density, then bound the lost starts.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer

noncomputable section

def LogDepth (z : ℕ → ℕ) (α : ℝ) : Prop :=
  Tendsto (fun x : ℕ => log (z x) / log x) atTop (𝓝 α)

def powerCut (a : ℕ → ℝ) (x : ℕ) := ⌊(x:ℝ) ^ a x⌋₊

def mainTerm (H : Finset ℕ) (α : ℝ) :=
  singularSeries H * (exp (-eulerMascheroniConstant) / α)^H.card

def scaledRough (H : Finset ℕ) (z : ℕ → ℕ) (x : ℕ) :=
  roughCount H (z x) x * scale H.card x

variable {α : ℝ} {a : ℕ → ℝ} {z : ℕ → ℕ} {H : Finset ℕ}

theorem LogDepth.grows (hz : LogDepth z α) (hα : 0 < α) : Tendsto z atTop atTop := by
  unfold LogDepth at hz
  have ht : Tendsto (fun x => log (z x)) atTop atTop := by
    refine (hz.pos_mul_atTop hα Mertens.log_grows).congr' ?_
    filter_upwards [eventually_gt_atTop 1] with x hx
    exact div_mul_cancel₀ _ (log_pos (by exact_mod_cast hx : (1:ℝ) < x)).ne'
  exact (tendsto_natCast_atTop_iff (R := ℝ)).mp
    (tendsto_atTop_mono (fun x => log_le_self (Nat.cast_nonneg (z x))) ht)

theorem powerCut_depth (ha : Tendsto a atTop (𝓝 α)) (hα : 0 < α) :
    LogDepth (powerCut a) α := by
  have ht := ha.sub (Mertens.log_grows.const_div_atTop (log 2))
  rw [sub_zero] at ht
  have he : ∀ᶠ x : ℕ in atTop, a x - log 2 / log x ≤ log (powerCut a x)/log x ∧
      log (powerCut a x)/log x ≤ a x := by
    filter_upwards [eventually_gt_atTop 1,ha.eventually_const_lt hα] with x hx hax
    have hx' : (1:ℝ) < x := by exact_mod_cast hx
    have hy := Real.one_le_rpow hx'.le hax.le
    have hp : (1:ℝ) ≤ powerCut a x := by
      exact_mod_cast (Nat.le_floor (by simpa using hy) : 1 ≤ ⌊(x:ℝ)^a x⌋₊)
    have hpos : (0:ℝ) < powerCut a x := by linarith
    have hl := log_le_log hpos (Nat.floor_le (by linarith : 0 ≤ (x:ℝ)^a x))
    have hu := log_le_log (by linarith : 0 < (x:ℝ)^a x)
      (show (x:ℝ)^a x ≤ 2*(powerCut a x:ℝ) by
        have h : (x:ℝ)^a x < (powerCut a x:ℝ)+1 := Nat.lt_floor_add_one _
        linarith)
    rw [log_rpow (by linarith)] at hl
    rw [log_rpow (by linarith),log_mul (by norm_num) hpos.ne'] at hu
    rw [sub_le_iff_le_add,← add_div,le_div_iff₀ (log_pos hx'),div_le_iff₀ (log_pos hx')]
    constructor <;> linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' ht ha
    (he.mono fun _ h => h.1) (he.mono fun _ h => h.2)

theorem sqrt_depth : LogDepth Nat.sqrt (1/2) := by
  have he : powerCut (fun _ => 1/2) = Nat.sqrt := by
    ext x
    rw [powerCut,← Real.sqrt_eq_rpow,Real.nat_floor_real_sqrt_eq_nat_sqrt]
  rw [← he]
  exact powerCut_depth tendsto_const_nhds (by norm_num)

theorem powerCut_le_sqrt (ha : ∀ᶠ x in atTop, a x ≤ 1/2) :
    ∀ᶠ x in atTop, powerCut a x ≤ Nat.sqrt x := by
  filter_upwards [ha,eventually_ge_atTop 1] with x hx hx'
  rw [powerCut,← Real.nat_floor_real_sqrt_eq_nat_sqrt,Real.sqrt_eq_rpow]
  exact Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hx') hx)

theorem sqrt_scale_zero (k : ℕ) :
    Tendsto (fun x : ℕ => (x.sqrt:ℝ) * scale k x) atTop (𝓝 0) := by
  have h := (scale_zero (k*2)).sqrt
  rw [Real.sqrt_zero] at h
  refine squeeze_zero' ?_ ?_ h
  · exact Eventually.of_forall fun x => mul_nonneg (Nat.cast_nonneg _)
      (div_nonneg (pow_nonneg (Real.log_natCast_nonneg _) _) (by positivity))
  filter_upwards [eventually_gt_atTop 0] with x hx
  have hl := Real.log_natCast_nonneg x
  have hx' : (0:ℝ) < x := by positivity
  unfold scale
  rw [Real.le_sqrt (by positivity) (by positivity),mul_pow,div_pow,pow_mul]
  have hs : (x.sqrt:ℝ)^2 ≤ x := by exact_mod_cast Nat.sqrt_le' x
  refine (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ (log x ^ k)^2 / (x:ℝ)^2)).trans_eq ?_
  field_simp
  ring

theorem depth_density (H : Finset ℕ) (hz : LogDepth z α) (hα : 0 < α) :
    Tendsto (fun x : ℕ => rho H (z x) * log x^H.card) atTop (𝓝 (mainTerm H α)) := by
  have hg := hz.grows hα
  unfold LogDepth at hz
  have ht := ((singularPartial_tendsto H).comp hg).mul
    (((Mertens.product_limit.comp hg).div hz hα.ne').pow H.card)
  refine ht.congr' ?_
  filter_upwards [hg.eventually (eventually_gt_atTop 1)] with x hx
  have hl := log_pos (by exact_mod_cast hx : (1:ℝ) < z x)
  have hp := rho_pos single_admissible (z x)
  simp only [Function.comp_apply,Pi.div_apply,singularPartial]
  rw [div_div_eq_mul_div,mul_right_comm,mul_div_cancel_right₀ _ hl.ne',mul_pow,
    ← mul_assoc,div_mul_cancel₀ _ (pow_pos hp _).ne']

theorem half_main (H : Finset ℕ) : mainTerm H (1/2) = prediction H := by
  rw [mainTerm,prediction,calibration,div_eq_mul_inv (singularSeries H),← inv_pow,
    exp_neg,inv_div,show (exp eulerMascheroniConstant)⁻¹ / (1 / 2) =
      2 / exp eulerMascheroniConstant by ring]

theorem plus_one_density (H : Finset ℕ) (hz : LogDepth z α) (hα : 0 < α) :
    Tendsto (fun x : ℕ => (x+1:ℝ) * rho H (z x) * scale H.card x)
      atTop (𝓝 (mainTerm H α)) := by
  have ht := ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 1).const_add 1
  rw [add_zero] at ht
  have hu := ht.mul (depth_density H hz hα)
  rw [one_mul] at hu
  refine hu.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  simp only [scale,Pi.mul_apply]
  field_simp
  ring

end
end TupleTransfer
