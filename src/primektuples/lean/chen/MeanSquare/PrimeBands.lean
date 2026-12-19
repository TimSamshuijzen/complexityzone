import MeanSquare.PrimePower
import MeanSquare.FixedBands

/-! Linear growth in J for the full prime-error bands, with a further
logarithmic saving for their imaginary parts. -/

open Finset Filter Real
noncomputable section
namespace TupleTransfer.MeanSquare

def bandScale (x J : ℕ) := (↑(2*x+1:ℕ):ℝ)^2*x^2*J
def narrowCost := 2*8000^2+60*(2*cap+12)^2
def endCost := (2+3*total)^2
def bandCost := narrowCost + 16*bulkRMS^2 + 256 + 12*endCost

lemma bandScale_nn (x J : ℕ) : 0 ≤ bandScale x J := by unfold bandScale; positivity
lemma bandCost_pos : 0 < bandCost := by unfold bandCost narrowCost endCost; positivity

variable {x J : ℕ} {L K : ℝ}

private lemma narrow_uniform (hx : 0 < x) (hg : log x ≤ K) (hp : 0 < K)
    (hu : ∀ α, ‖ft (residual K) (2*x) α‖ ≤ 4000*((↑(2*x:ℕ):ℝ)/K^4))
    (hj : (J:ℝ) ≤ K^4) :
    power (2*x+1) (band J (primeError x K)) ≤ bandScale x J * (8000^2/K^2) := by
  let M := 2*x+1
  let A := spectrum M x weight (residual K)
  have hw : energy x weight ≤ (x:ℝ)*K^2 :=
    (RMS.of_abs (x:=x) (f:=weight) hp.le fun i hi => by
      rw [abs_of_nonneg (weight_nonneg _)]
      exact (weight_le (mem_Icc.mp hi).2 hx).trans hg).le
  have he := cancellation_bound weight (residual K) (by omega : 2*x < 2*x+1) hu J
  have ht := variation_nonneg M J A
  have hd : 0 ≤ (J:ℝ)^2*M*corr x weight (residual K) 0 ^ 2 := by positivity
  apply ((le_add_of_nonneg_right ht).trans (le_add_of_nonneg_right hd) |>.trans he).trans
  have hm : (x:ℝ) ≤ M := by exact_mod_cast (show x ≤ M by omega)
  calc
    _ ≤ (J:ℝ)^2*M*(4000*((↑(2*x:ℕ):ℝ)/K^4))^2*(M*K^2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact hw.trans (mul_le_mul_of_nonneg_right hm (sq_nonneg _))
    _ = bandScale x J * (8000^2/K^2) * (J/K^4) := by
      unfold bandScale M;push_cast;field_simp;ring
    _ ≤ _ := mul_le_of_le_one_right (mul_nonneg (bandScale_nn _ _) (by positivity))
      ((div_le_one (by positivity)).mpr hj)

theorem narrow_power (hx : 0 < x) (hj : 0 < J) (hl : 1 ≤ L) (hg : log x ≤ L)
    (ht : AccurateAt (2*x) L) (hk : AccurateAt (2*x) K) (hk' : L^4 ≤ K)
    (hu : ∀ α, ‖ft (residual K) (2*x) α‖ ≤ 4000*((↑(2*x:ℕ):ℝ)/K^4))
    (hw : (J:ℝ) ≤ K^4) :
    power (2*x+1) (band J (primeError x L)) ≤ bandScale x J * (narrowCost/L^8) := by
  have hp := zero_lt_one.trans_le hl
  have hq : L ≤ K := (le_self_pow₀ hl (by decide : 4 ≠ 0)).trans hk'
  have hf := (narrow_uniform hx (hg.trans hq) (hp.trans_le hq) hu hw).trans
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity)
      (by positivity : 0 < (L^4)^2) (pow_le_pow_left₀ (by positivity) hk' 2)) (bandScale_nn _ _))
  have he := transition_power (M:=2*x+1) rfl hx hj hl hq ht hk
  refine (split_power (2*x+1) x J L K).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left hf zero_le_two)
    (mul_le_mul_of_nonneg_left he zero_le_two)).trans_eq ?_
  unfold bandScale narrowCost
  ring

private lemma end_bound (hl : 1 ≤ L) (hw : L^12 ≤ (J:ℝ)) :
    (2*L^2+3*total)^2 ≤ J*(endCost/L^8) := by
  have hn := (approx_bound 0 0).nn
  have hp := zero_lt_one.trans_le hl
  have he : 2*L^2+3*total ≤ L^2*(2+3*total) := by
    linarith only [mul_le_mul_of_nonneg_right (one_le_pow₀ (n:=2) hl) hn]
  calc
    _ ≤ (L^2*(2+3*total))^2 := pow_le_pow_left₀ (by positivity) he 2
    _ = L^12*(endCost/L^8) := by unfold endCost; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hw (by unfold endCost;positivity)

theorem broad_power (hx : 0 < x) (hl : 1 ≤ L) (hg : log (↑(2*x:ℕ)) ≤ L)
    (ht : AccurateAt (2*x) L) (hw : L^12 ≤ (J:ℝ)) :
    power (2*x+1) (band J (primeError x L)) ≤ bandScale x J * bandCost ∧
    imagPower (2*x+1) (band J (primeError x L)) ≤ bandScale x J * (bandCost/L^8) := by
  have hp := zero_lt_one.trans_le hl
  have he := end_bound hl hw
  have hn : 0 ≤ endCost := sq_nonneg _
  have hs : 0 ≤ narrowCost := by unfold narrowCost;positivity
  have hc : 16*bulkRMS^2+12*endCost ≤ bandCost := by unfold bandCost;linarith
  have hd : 256+3*endCost ≤ bandCost := by unfold bandCost;linarith [sq_nonneg bulkRMS]
  unfold bandScale
  rw [mul_assoc _ (J:ℝ),mul_assoc _ (J:ℝ)]
  constructor
  · refine (prime_edge_power hx hl hg ht J).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hu := he.trans (mul_le_mul_of_nonneg_left (div_le_self hn (one_le_pow₀ hl))
      (Nat.cast_nonneg J))
    linarith only [hu,mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg J)]
  refine (imaginary_edge_power hx hg ht J).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hu : (8/L^68)^2 ≤ 64/L^8 := by
    rw [div_pow,← pow_mul,show (8:ℝ)^2 = 64 by norm_num]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ hl (by decide))
  have hv := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hd
    (show 0 ≤ L^8 by positivity)) (Nat.cast_nonneg J)
  simp only [div_eq_mul_inv] at he hv hu ⊢
  linarith only [hv,he,mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg J)]

/-- One threshold works simultaneously for every positive band width.
The model scale is fixed before the width is chosen. -/
theorem prime_band_power (b : ℕ) (hb : 0 < b) :
    ∀ᶠ x : ℕ in atTop, ∀ J : ℕ, 0 < J →
      power (2*x+1) (band J (primeError x (scale b x))) ≤ bandScale x J * bandCost ∧
      imagPower (2*x+1) (band J (primeError x (scale b x))) ≤
        bandScale x J * (bandCost/(scale b x)^8) := by
  filter_upwards [double_limit.eventually (accurate_power b),
    double_limit.eventually (accurate_power (b*4)),
    double_limit.eventually (uniform_fourier_power (b*4) (by positivity)),
    log_large 1,eventually_gt_atTop 0] with x ht hk hu hg hx
  intro J hj
  let L := scale b x
  have he : log x ≤ log (2*x:ℕ) := log_le_log (by positivity)
    (by exact_mod_cast (show x ≤ 2*x by omega))
  have hd : log (2*x:ℕ) ≤ L := le_self_pow₀ (hg.trans he) hb.ne'
  have hl := hg.trans (he.trans hd)
  rcases le_total (L^12) (J:ℝ) with hw|hw
  · exact broad_power hx hl hd ht hw
  have hf : (log (2*x:ℕ))^(b*4) = L^4 := pow_mul _ _ _
  rw [hf] at hk hu
  have hs := narrow_power hx hj hl (he.trans hd) ht hk le_rfl hu
    (by rw [← pow_mul];exact hw.trans (pow_le_pow_right₀ hl (by decide)))
  have hc : narrowCost ≤ bandCost := by
    unfold bandCost endCost
    linarith only [sq_nonneg bulkRMS,sq_nonneg (2+3*total)]
  have hi := hs.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hc (by positivity))
    (bandScale_nn _ _))
  exact ⟨hi.trans (mul_le_mul_of_nonneg_left (div_le_self bandCost_pos.le (one_le_pow₀ hl))
    (bandScale_nn _ _)),(imag_le _ _).trans hi⟩

/-- The extra logarithmic saving also holds for the full power on
bands of any fixed logarithmic width, at the same fixed model scale. -/
theorem logarithmic_band_power (b : ℕ) (hb : 0 < b) (A : ℕ) :
    ∀ᶠ x : ℕ in atTop, ∀ J : ℕ, 0 < J → (J:ℝ) ≤ (log (2*x:ℕ))^A →
      power (2*x+1) (band J (primeError x (scale b x))) ≤
        bandScale x J * (narrowCost/(scale b x)^8) := by
  let k := b*4+A
  have hk : 0 < k := by omega
  filter_upwards [double_limit.eventually (accurate_power b),
    double_limit.eventually (accurate_power k),
    double_limit.eventually (uniform_fourier_power k hk),
    log_large 1,eventually_gt_atTop 0] with x ht hu hf hg hx
  intro J hj hw
  have he : log x ≤ log (2*x:ℕ) := log_le_log (by positivity)
    (by exact_mod_cast (show x ≤ 2*x by omega))
  have hd : log (2*x:ℕ) ≤ scale b x := le_self_pow₀ (hg.trans he) hb.ne'
  apply narrow_power hx hj (hg.trans (he.trans hd)) (he.trans hd) ht hu _ hf
  · rw [← pow_mul]
    exact hw.trans (pow_le_pow_right₀ (hg.trans he) (by omega))
  unfold scale
  rw [← pow_mul]
  exact pow_le_pow_right₀ (hg.trans he) (by omega)

end TupleTransfer.MeanSquare
