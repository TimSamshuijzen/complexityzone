import MeanSquare.OddBands

/-! The prediction on both signs of the Fourier grid uses the full
singular series. The negative lags include a second, wrapped interval. -/

open Finset Filter Real
noncomputable section
namespace TupleTransfer.MeanSquare

def prediction (M x h : ℕ) : ℝ :=
  if h ≤ x then (x:ℝ)*series h else
    let r := M-h
    (↑(r-1:ℕ):ℝ)*series h + ((x:ℝ)-r)*series r

def predictedSpectrum (M x j : ℕ) :=
  ft (prediction M x) (M-1) (-freq M j)

def modelGap (M x : ℕ) (L : ℝ) (j : ℕ) :=
  centered M x weight (model (radius L)) j - predictedSpectrum M x j

def seriesError (L : ℝ) (r : ℕ) := |approx (radius L) r - series r| + 6/L^68

variable {x r M J : ℕ} {L : ℝ}

lemma seriesError_rms (hl : 1 ≤ L) (t : ℕ) :
    RMS t (seriesError L) ((cap+6)/L^4) := by
  have hp := zero_lt_one.trans_le hl
  have ha : RMS t (fun r => |approx (radius L) r - series r|) (cap/L^4) := by
    refine ((series_tail t (radius L)).weaken (tail_rate_at hp)).mono ?_
    intro i _
    rw [abs_abs,abs_sub_comm]
  have hb : RMS t (fun _ => 6/L^68) (6/L^68) :=
    RMS.of_abs (by positivity) fun _ _ => le_of_eq (abs_of_nonneg (by positivity))
  apply (ha.add hb).weaken
  rw [add_div]
  exact add_le_add le_rfl (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_right₀ hl (by decide)))

lemma reflected_rms {f : ℕ → ℝ} {C : ℝ} (hm : M = 2*x+1) (hx : 0 < x)
    (hf : RMS M f C) : RMS x (fun r => f (M-r)) (2*C) := by
  have hn := hf.nn
  refine ⟨by positivity,?_⟩
  have hu : (M:ℝ) ≤ 4*x := by exact_mod_cast (show M ≤ 4*x by omega)
  exact ((reflect_energy f hm).trans hf.le).trans (by
    linarith only [mul_le_mul_of_nonneg_right hu (sq_nonneg C)])

lemma model_forward (ht : AccurateAt (2*x) L) (r : ℕ) :
    |corr x weight (model (radius L)) r - x*series r| ≤ x*seriesError L r := by
  have he : |corr x weight (model (radius L)) r - x*approx (radius L) r| ≤ x*(2/L^68) :=
    (approx_test_at ht (show x ≤ 2*x by omega) r).trans_eq (by push_cast; ring)
  refine (abs_sub_le _ (x*approx (radius L) r) _).trans ?_
  rw [← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg x : (0:ℝ) ≤ x)]
  unfold seriesError
  simp only [div_eq_mul_inv] at he ⊢
  linarith only [he,show 0 ≤ (x:ℝ)*(L^68)⁻¹ by positivity]

lemma model_backward (ht : AccurateAt (2*x) L) (hr : r ≤ x) (M : ℕ) :
    |backward M x weight (model (radius L)) r -
      (↑(r-1:ℕ)*series (M-r) + ((x:ℝ)-r)*series r)| ≤
        x*seriesError L r + r*seriesError L (M-r) := by
  let s := reflected (radius L) r
  let F := model (radius L)
  let a := approx (radius L)
  have he (n) (hn : n ≤ x) (h) : |corr n weight F h - n*a h| ≤ x*(2/L^68) :=
    (approx_test_at ht (show n ≤ 2*x by omega) h).trans_eq (by push_cast; ring)
  have hf : a s = a r := reflected_main _ _
  have hv := abs_le.mp (he x le_rfl s)
  have hw := abs_le.mp (he r hr s)
  have hz := abs_le.mp (he (r-1) (by omega) (M-r))
  rw [hf] at hv hw
  have ha : |((x:ℝ)-r)*(a r-series r)| ≤ x*|a r-series r| := by
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hr) : 0 ≤ (x:ℝ)-r)]
    exact mul_le_mul_of_nonneg_right (sub_le_self _ (Nat.cast_nonneg _)) (abs_nonneg _)
  have hb : |(↑(r-1:ℕ):ℝ)*(a (M-r)-series (M-r))| ≤ r*|a (M-r)-series (M-r)| := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (r-1) : (0:ℝ) ≤ ↑(r-1:ℕ))]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) (abs_nonneg _)
  rw [backward,reverse_model _ _ hr,abs_le]
  unfold seriesError
  simp only [div_eq_mul_inv] at hv hw hz ⊢
  constructor <;> linarith only [hv,hw,hz,abs_le.mp ha,abs_le.mp hb,
    show 0 ≤ (r:ℝ)*(L^68)⁻¹ by positivity]

lemma modelGap_invert (hm : M = 2*x+1) (hr : r ∈ Icc 1 x) (ht : AccurateAt (2*x) L) :
    ‖transform M (modelGap M x L) r‖ ≤ M*(x*seriesError L r+r*seriesError L (M-r)) ∧
    ‖transform M (modelGap M x L) (M-r)‖ ≤ M*(x*seriesError L r+r*seriesError L (M-r)) := by
  obtain ⟨hp,hh⟩ := mem_Icc.mp hr
  let F := model (radius L)
  have he (i) (hi : 1 ≤ i) (hu : i < M) :
      transform M (modelGap M x L) i =
        transform M (centered M x weight F) i - (M:ℂ)*prediction M x i := by
    simp only [transform,modelGap,predictedSpectrum,mul_sub,sum_sub_distrib]
    rw [invert _ (by omega : M-1 < M) hi (by omega)]
  have h1 : transform M (centered M x weight F) r = (M:ℂ)*corr x weight F r :=
    centered_invert weight F (by omega) hp hh
  have h2 : prediction M x (M-r) = ↑(r-1:ℕ)*series (M-r) + ((x:ℝ)-r)*series r := by
    simp only [prediction,if_neg (by omega : ¬ M-r ≤ x),Nat.sub_sub_self (by omega : r ≤ M)]
  rw [he r hp (by omega),he (M-r) (by omega) (by omega),h1,reverse_invert weight F hp hh hm,h2,
    show prediction M x r = (x:ℝ)*series r from if_pos hh]
  simp only [← mul_sub,← Complex.ofReal_sub,norm_mul,Complex.norm_natCast,
    Complex.norm_real,Real.norm_eq_abs]
  constructor <;> apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg M)
  · exact (model_forward ht r).trans (le_add_of_nonneg_right (by unfold seriesError;positivity))
  exact model_backward ht hh M

/-- Passing from the finite model to the complete singular series costs
O(M² x² J / L⁸), uniformly over all widths. -/
theorem model_series_power (hm : M = 2*x+1) (hx : 0 < x) (hj : 0 < J)
    (hl : 1 ≤ L) (ht : AccurateAt (2*x) L) :
    power M (band J (modelGap M x L)) ≤
      (M:ℝ)^2*x^2*J*(64*((cap+6)/L^4)^2) := by
  have hM : 0 < M := by omega
  have hp (j) : modelGap M x L (j+M) = modelGap M x L j := by
    simp only [modelGap,predictedSpectrum,centered_period hM,ft_neg]
    simp only [ft,phase_period hM]
  have hz : transform M (modelGap M x L) 0 = 0 := by
    have hc := centered_zero weight (model (radius L)) (by omega : 2*x < M)
    unfold transform at hc
    simp only [transform,modelGap,predictedSpectrum,mul_sub,sum_sub_distrib,hc,invert_zero _ hM,sub_zero]
  refine (edge_power hm hx hp hz J (seriesError_rms hl)
    (reflected_rms hm hx (seriesError_rms hl M)) (fun _ hr => modelGap_invert hm hr ht)).trans ?_
  have hi : (1:ℝ) ≤ J := by exact_mod_cast hj
  linarith only [mul_le_mul_of_nonneg_right hi
    (show 0 ≤ (M:ℝ)^2*x^2*((cap+6)/L^4)^2 by positivity)]

end TupleTransfer.MeanSquare
