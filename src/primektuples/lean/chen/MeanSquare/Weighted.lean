import MeanSquare.Series
import MeanSquare.Uniform

/-!
The uniform Fourier error costs log⁻⁴ N. A trivial bound for the first
prime weight costs log N, and restricting the gaps costs √(x/H).
-/

open Finset Filter Real
noncomputable section
namespace TupleTransfer.MeanSquare

def weighted (x h : ℕ) := (x:ℝ)⁻¹*corr x weight weight h
def lengthOK (x H : ℕ) := H ≤ x ∧ (x:ℝ) ≤ H*(log x)^4
def loss (x : ℕ) := 8000/log (2*x:ℕ) + 2/(log (2*x:ℕ))^68
def seriesLoss (x : ℕ) := loss x + (total-budget (cutoff (2*x)))

lemma double_limit : Tendsto (fun x : ℕ => 2*x) atTop atTop :=
  tendsto_atTop_mono (fun x => by change x ≤ 2*x; omega) tendsto_id

lemma log_limit : Tendsto (fun x : ℕ => log x) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

lemma loss_limit : Tendsto loss atTop (nhds 0) := by
  have ht := log_limit.comp double_limit
  unfold loss
  simpa only [add_zero,Function.comp_def] using (ht.const_div_atTop (8000:ℝ)).add
    (((tendsto_pow_atTop (by decide : 68 ≠ 0)).comp ht).const_div_atTop (2:ℝ))

lemma seriesLoss_limit : Tendsto seriesLoss atTop (nhds 0) := by
  unfold seriesLoss
  simpa only [sub_self,add_zero,Function.comp_def] using loss_limit.add (tendsto_const_nhds (x:=total) |>.sub
    (budget_limit.comp (cutoff_limit.comp double_limit)))

lemma mean_from_residual {x H : ℕ} {L b : ℝ} (hx : 0 < x)
    (ht : AccurateAt (2*x) L) (hp : 0 < L)
    (hF : RMS H (corr x weight (residual L)) (x*b)) :
    RMS H (fun h => weighted x h - approx (radius L) h) (b + 2/L^68) := by
  let F := corr x weight (residual L)
  let G := fun h => corr x weight (model (radius L)) h - (x:ℝ)*approx (radius L) h
  have hG : RMS H G (x*(2/L^68)) := by
    refine RMS.of_abs (by positivity) fun h _ => ?_
    have he := approx_test_at ht (show x ≤ 2*x by omega) h
    exact he.trans_eq (show (↑(2*x:ℕ):ℝ)/L^68 = (x:ℝ)*(2/L^68) by push_cast; ring)
  have he := (hF.add hG).smul (inv_nonneg.mpr (Nat.cast_nonneg x))
  rw [← mul_add,inv_mul_cancel_left₀ (by positivity : (x:ℝ) ≠ 0)] at he
  apply he.mono
  intro i _
  have hid : F i + G i = corr x weight weight i - (x:ℝ)*approx (radius L) i := by
    simp [F,G,corr,residual,mul_sub,sum_sub_distrib]
  rw [hid,weighted,mul_sub,inv_mul_cancel_left₀ (by positivity : (x:ℝ) ≠ 0)]

lemma main_error :
    ∀ᶠ x : ℕ in atTop, ∀ H, lengthOK x H →
      RMS H (fun h => weighted x h - approx (cutoff (2*x)) h) (loss x) := by
  filter_upwards [double_limit.eventually uniform_fourier,double_limit.eventually accurate,
    log_large 1,eventually_gt_atTop 0] with x hu ht hl hx
  intro H hh
  let L := log (2*x:ℕ)
  have hlx : log x ≤ L := log_le_log (by positivity) (by exact_mod_cast
    (show x ≤ 2*x by omega))
  have hp : 0 < L := by linarith
  have hsize : (x:ℝ) ≤ H*L^4 := hh.2.trans (by gcongr)
  have hw : energy x weight ≤ (x:ℝ)*L^2 :=
    (RMS.of_abs (x:=x) (f:=weight) hp.le fun i hi => by
      rw [abs_of_nonneg (weight_nonneg _)]
      exact (weight_le (mem_Icc.mp hi).2 hx).trans hlx).le
  let F := corr x weight (err (2*x))
  have hF : RMS H F (x*(8000/L)) := by
    refine ⟨by positivity,?_⟩
    have hc : energy H F ≤ energy x F :=
      sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hh.1) fun _ _ _ => sq_nonneg _
    apply (hc.trans (bessel weight _ x hu)).trans
    change (4000*((↑(2*x:ℕ):ℝ)/L^4))^2 * energy x weight ≤ _
    calc
      _ ≤ (4000*((↑(2*x:ℕ):ℝ)/L^4))^2 * ((x:ℝ)*L^2) := by gcongr
      _ = (x:ℝ)*(x*(8000/L))^2/L^4 := by push_cast; field_simp; ring
      _ ≤ _ := by
        rw [div_le_iff₀ (by positivity),mul_right_comm (H:ℝ)]
        gcongr
  exact mean_from_residual hx ht hp hF

lemma weighted_results :
    ∀ᶠ x : ℕ in atTop, ∀ H, lengthOK x H →
      RMS H (fun h => weighted x h - series h) (seriesLoss x) ∧
      RMS H (weighted x) (1+total) := by
  filter_upwards [main_error,loss_limit.eventually (gt_mem_nhds zero_lt_one)] with x he hl
  intro H hh
  have h := he H hh
  constructor
  · simpa only [sub_sub_sub_cancel_right,seriesLoss] using
      h.sub (series_tail H (cutoff (2*x)))
  · simpa only [sub_add_cancel] using
      (h.weaken hl.le).add (approx_bound (cutoff (2*x)) H)

lemma lengthOK.pos {x H : ℕ} (h : lengthOK x H) (hx : 0 < x) : 0 < H := by
  by_contra! h0
  have hs := h.2
  rw [Nat.eq_zero_of_le_zero h0,Nat.cast_zero,zero_mul] at hs
  exact (not_le_of_gt (by exact_mod_cast hx : (0:ℝ) < x)) hs

theorem weighted_mean_square (H : ℕ → ℕ) (hH : ∀ᶠ x in atTop, lengthOK x (H x)) :
    Tendsto (fun x : ℕ => energy (H x) (fun h => weighted x h - series h) / (H x:ℝ))
      atTop (nhds 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ => div_nonneg
    (energy_nonneg _ _) (Nat.cast_nonneg _)) ?_
    (show Tendsto (fun x => seriesLoss x ^ 2) atTop (nhds 0) by simpa using seriesLoss_limit.pow 2)
  filter_upwards [weighted_results,hH,eventually_gt_atTop 0] with x hx hh h
  exact (div_le_iff₀' (by exact_mod_cast hh.pos h : (0:ℝ) < H x)).mpr (hx _ hh).1.le

end TupleTransfer.MeanSquare
