import MeanSquare.PrimeBands
import MeanSquare.Lengths

/-! The exact variation saved inside a band, and the remaining real test. -/

open Finset Filter Real
noncomputable section
namespace TupleTransfer.MeanSquare

/-- The quadratic contribution is absorbed by the squared differences
within bands, up to an explicit linear remainder. -/
theorem prime_variation (b : ℕ) (hb : 0 < b) :
    ∀ᶠ x : ℕ in atTop, ∀ J : ℕ, 0 < J →
      let A := primeError x (scale b x)
      (J:ℝ)^2 * power (2*x+1) A - bandScale x J * bandCost ≤ variation (2*x+1) J A := by
  filter_upwards [prime_band_power b hb] with x hp
  intro J hj
  let A := primeError x (scale b x)
  have he (j) : A (j+(2*x+1)) = A j := centered_period (Nat.succ_pos _) _ _ _ j
  change (J:ℝ)^2 * power (2*x+1) A - _ ≤ variation (2*x+1) J A
  rw [← band_identity J he]
  exact sub_le_iff_le_add.mpr (by rw [add_comm];exact add_le_add le_rfl (hp J hj).1)

/-- One real statistic, with the original fixed model of exponent 2
used for converting weighted counts to unweighted counts. -/
def RealBandBound (x H : ℕ) : Prop :=
  let J := width x H
  realPower (2*x+1) (band J (primeError x (scale 2 x))) ≤
    bandScale x J * (1/(scale 2 x)^2)

lemma band_of_real :
    ∀ᶠ x : ℕ in atTop, ∀ H : ℕ, 0 < H → RealBandBound x H → BandBound x H (scale 2 x) := by
  filter_upwards [prime_band_power 2 (by decide),double_limit.eventually (log_large (bandCost+1))]
    with x h hb
  intro H hh hr
  let M := 2*x+1
  let L := scale 2 x
  let J := width x H
  let A := band J (primeError x L)
  have hi : imagPower M A ≤ bandScale x J * (bandCost/L^8) := (h J (Nat.succ_pos _)).2
  have ht := bandCost_pos
  have hl : 1 ≤ log (2*x:ℕ) := by linarith
  have hu : log (2*x:ℕ) ≤ L := le_self_pow₀ hl (by decide : 2 ≠ 0)
  have hp := zero_lt_one.trans_le (hl.trans hu)
  have hv : bandCost ≤ L^6 :=
    ((show bandCost ≤ log (2*x:ℕ) by linarith).trans hu).trans
      (le_self_pow₀ (hl.trans hu) (by decide : 6 ≠ 0))
  have hd : bandCost/L^8 ≤ 1/L^2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact (mul_le_mul_of_nonneg_right hv (sq_nonneg _)).trans_eq (by ring)
  have hm : (M:ℝ) ≤ 16*J*H := by exact_mod_cast width_lower x hh
  change realPower M A ≤ bandScale x J * (1/L^2) at hr
  change power M A ≤ (J:ℝ)^2*M*(H*(x*(8000/L))^2)
  rw [power_parts]
  refine (add_le_add hr (hi.trans (mul_le_mul_of_nonneg_left hd (bandScale_nn _ _)))).trans ?_
  change (M:ℝ)^2*x^2*J*(1/L^2) + (M:ℝ)^2*x^2*J*(1/L^2) ≤ _
  simp only [div_eq_mul_inv,← inv_pow]
  linarith only [mul_le_mul_of_nonneg_right hm
    (show 0 ≤ (M:ℝ)*x^2*J*(L⁻¹)^2 by positivity),
    show 0 ≤ (J:ℝ)^2*M*H*x^2*(L⁻¹)^2 by positivity]

/-- No lower restriction on the gap range apart from positivity.
The real-part estimate is a hypothesis here. -/
theorem count_of_real_band :
    ∀ᶠ x : ℕ in atTop, ∀ H : ℕ, 0 < H → H ≤ x → RealBandBound x H →
      RMS H (fun h => scaled x h - series h) (allowance x) := by
  filter_upwards [count_of_band,band_of_real,double_limit.eventually (accurate_power 2)]
    with x hc hb ht
  exact fun H hh hx hr => hc H hx (scale 2 x) le_rfl ht (hb H hh hr)

/-- The new real test recovers the full previous range. -/
theorem real_band_logarithmic (A : ℕ) :
    ∀ᶠ x : ℕ in atTop, ∀ H : ℕ, 0 < H → H ≤ x → (x:ℝ) ≤ H*(log x)^A →
      RealBandBound x H := by
  filter_upwards [logarithmic_band_power 2 (by decide) (A+1),log_large 4,
    double_limit.eventually (log_large narrowCost)] with x he hg hn
  intro H hh hx hw
  let J := width x H
  let L := scale 2 x
  have hj : 0 < J := Nat.succ_pos _
  have hx' := hh.trans_le hx
  have ht : log x ≤ log (2*x:ℕ) := log_le_log (by positivity)
    (by exact_mod_cast (show x ≤ 2*x by omega))
  have hl : 1 ≤ log (2*x:ℕ) := by linarith
  have hu : log (2*x:ℕ) ≤ L := le_self_pow₀ hl (by decide : 2 ≠ 0)
  have hp := zero_lt_one.trans_le (hl.trans hu)
  have hi : (J:ℝ) ≤ log (2*x:ℕ) ^ (A+1) := by
    have hr : J*H ≤ 4*x := by
      have hv : 16*(J-1)*H ≤ 2*x+1 := width_ok x H
      rw [mul_assoc] at hv
      have hm : J*H = (J-1)*H + H := by rw [← Nat.succ_mul, show (J-1).succ = J by omega]
      omega
    apply (mul_le_mul_iff_right₀ (show (0:ℝ) < H by positivity)).mp
    calc
      _ ≤ 4*(x:ℝ) := by rw [mul_comm];exact_mod_cast hr
      _ ≤ 4*(H*(log x)^A) := mul_le_mul_of_nonneg_left hw (by norm_num)
      _ ≤ log (2*x:ℕ)*(H*log (2*x:ℕ)^A) := by gcongr; linarith
      _ = _ := by ring
  have hc : narrowCost ≤ L^6 :=
    (hn.trans hu).trans (le_self_pow₀ (hl.trans hu) (by decide : 6 ≠ 0))
  have hd : narrowCost/L^8 ≤ 1/L^2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact (mul_le_mul_of_nonneg_right hc (sq_nonneg _)).trans_eq (by ring)
  have ha := (he J hj hi).trans (mul_le_mul_of_nonneg_left hd (bandScale_nn _ _))
  rw [power_parts] at ha
  exact (le_add_of_nonneg_right (show 0 ≤ imagPower (2*x+1) (band J (primeError x L))
    from sum_nonneg fun _ _ => sq_nonneg _)).trans ha

end TupleTransfer.MeanSquare
