import MeanSquare.Weighted

/-!
Remove both logarithmic weights. Only the smaller prime is bounded by x.
The discarded initial segment has at most x/log⁴ x possible starts.
-/

open BitstringSieve
open Finset Filter Real
noncomputable section
namespace TupleTransfer.MeanSquare

def scaled (x h : ℕ) := (tupleCount {0,h} x:ℝ)*(log x)^2/x
def contribution (x h n : ℕ) :=
  if n.Prime ∧ (n+h).Prime then (log x)^2 else 0
def slack (x : ℕ) := 4 * (log (log x) + 1)

lemma count_sum (x h : ℕ) :
    (tupleCount {0,h} x:ℝ)*(log x)^2 = ∑ n ∈ Icc 1 x, contribution x h n := by
  have he : (range (x+1)).filter (fun a => ∀ j ∈ ({0,h}:Finset ℕ), (a+j).Prime) =
      (Icc 1 x).filter (fun n => n.Prime ∧ (n+h).Prime) := by
    ext n
    simp only [mem_filter,mem_range,Nat.lt_succ_iff,forall_mem_insert,mem_singleton,forall_eq,
      add_zero,mem_Icc]
    exact ⟨fun ⟨a,b,c⟩ => ⟨⟨b.one_le,a⟩,b,c⟩,fun h => ⟨h.1.2,h.2⟩⟩
  rw [tupleCount,he,← nsmul_eq_mul,← sum_const,sum_filter]
  rfl

lemma slack_limit : Tendsto (fun x : ℕ => slack x/log x) atTop (nhds 0) := by
  have h : Tendsto (fun t : ℝ => log t/t) atTop (nhds 0) := by
    simpa using (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1)).tendsto_div_nhds_zero
  have ht := ((h.comp log_limit).add (log_limit.const_div_atTop (1:ℝ))).const_mul (4:ℝ)
  simp only [slack,mul_div_assoc,add_div]
  simpa only [Function.comp_def,add_zero,mul_zero] using ht

private lemma product_bound {L d a b : ℝ} (hl : 0 < L) (hd : 0 ≤ d) (hu : d ≤ L/2)
    (ha : L-d ≤ a) (hb : a ≤ b) (hc : b ≤ L+d) :
    |L^2 - a*b| ≤ 12*(d/L)*(a*b) := by
  have h1 : (L-d)^2 ≤ a*b := by rw [sq];gcongr <;> linarith
  have h2 : a*b ≤ (L+d)^2 := by rw [sq];gcongr <;> linarith
  have h3 : (L/2)^2 ≤ a*b := by rw [sq];gcongr <;> linarith
  have he : |L^2-a*b| ≤ 3*d*L := by
    rw [abs_le]
    constructor <;> nlinarith
  exact he.trans ((show 3*d*L = 12*(d/L)*(L/2)^2 by field_simp;ring).trans_le
    (mul_le_mul_of_nonneg_left h3 (by positivity)))

private lemma at_start {x n h : ℕ} (hh : h ≤ x) (hi : n ∈ Icc 1 x) (hl : 1 ≤ log x)
    (hu : slack x ≤ log x/2) :
    |contribution x h n - weight n*weight (n+h)| ≤
      (if n ≤ ⌊x/(log x)^4⌋₊ then 4*(log x)^2 else 0) +
      12*(slack x/log x)*(weight n*weight (n+h)) := by
  obtain ⟨hn,ht⟩ := mem_Icc.mp hi
  have h0 : 0 < log x := by linarith
  have h1 : 0 < (n:ℝ) := by exact_mod_cast hn
  have h2 : 0 < (x:ℝ) := by exact_mod_cast hn.trans ht
  have hd : 0 ≤ slack x := by unfold slack; have := log_nonneg hl; positivity
  by_cases hp : n.Prime ∧ (n+h).Prime
  · rw [contribution,if_pos hp,weight,if_pos hp.1,weight,if_pos hp.2]
    have ha := log_nonneg (by exact_mod_cast hn : (1:ℝ) ≤ n)
    have hb : log n ≤ log (n+h:ℕ) := log_le_log h1 (by exact_mod_cast Nat.le_add_right n h)
    have hc : log (n+h:ℕ) ≤ log x+slack x := by
      have he := log_le_log (x:=(n+h:ℕ)) (by positivity)
        (show (↑(n+h:ℕ):ℝ) ≤ 2*x by exact_mod_cast (show n+h ≤ 2*x by omega))
      rw [log_mul (by norm_num) h2.ne'] at he
      unfold slack
      linarith [log_nonneg hl,Real.log_two_lt_d9]
    split_ifs with hcut
    · have h3 : log n*log (n+h :ℕ) ≤ (2*log x)^2 := by rw [sq];gcongr <;> linarith
      have h4 : 0 ≤ log (n+h :ℕ) := ha.trans hb
      refine le_add_of_le_of_nonneg ?_ (by positivity)
      rw [abs_le]
      constructor <;> nlinarith
    rw [zero_add]
    apply product_bound h0 hd hu _ hb hc
    have hg : (x:ℝ)/(log x)^4 < n := lt_of_not_ge (fun he => hcut (Nat.le_floor he))
    have he := log_le_log (by positivity) hg.le
    rw [log_div h2.ne' (by positivity),log_pow] at he
    unfold slack; push_cast at he; linarith
  have hw : weight n*weight (n+h) = 0 := by
    unfold weight
    split_ifs <;> simp_all
  rw [contribution,if_neg hp,hw,sub_zero,abs_zero,mul_zero,add_zero]
  split <;> positivity

lemma remove_weights :
    ∀ᶠ x : ℕ in atTop, ∀ h ≤ x, |scaled x h - weighted x h| ≤
      4/(log x)^2 + 12*(slack x/log x)*weighted x h := by
  filter_upwards [log_large 1,eventually_gt_atTop 0,slack_limit.eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with x hl hx hu
  intro h hh
  have hp : 0 < log x := by linarith
  have hs : slack x ≤ log x/2 := by
    have := (div_lt_iff₀ hp).mp hu
    linarith
  let k := ⌊x/(log x)^4⌋₊
  have ht : ∑ n ∈ Icc 1 x, (if n ≤ k then 4*(log x)^2 else 0) ≤ (x:ℝ)*(4/(log x)^2) := by
    have hsub : (Icc 1 x).filter (· ≤ k) ⊆ Icc 1 k :=
      fun n hn => mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hn).1).1,(mem_filter.mp hn).2⟩
    have he : (#((Icc 1 x).filter (· ≤ k)):ℝ) ≤ x/(log x)^4 :=
      (Nat.cast_le.mpr (show #((Icc 1 x).filter (· ≤ k)) ≤ k by simpa using card_le_card hsub)).trans (Nat.floor_le (by positivity))
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ 4*(log x)^2)).trans_eq (by field_simp)
  have he : corr x weight weight h = ∑ n ∈ Icc 1 x, weight n * weight (n+h) :=
    (sum_one (fun n => weight n * weight (n+h)) x).symm
  have hb := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s:=Icc 1 x)
    (fun n hn => at_start hh hn hl hs))
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← he,← count_sum] at hb
  rw [scaled,weighted,div_eq_inv_mul,← mul_sub,abs_mul,abs_of_pos (by positivity)]
  refine (mul_le_mul_of_nonneg_left (hb.trans (add_le_add_left ht _)) (by positivity)).trans_eq ?_
  field_simp

def allowance (x : ℕ) :=
  (4/(log x)^2 + 12*(slack x/log x)*(1+total)) + seriesLoss x

lemma allowance_limit : Tendsto allowance atTop (nhds 0) := by
  have hh := ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp log_limit).const_div_atTop (4:ℝ)
  unfold allowance
  simpa only [Function.comp_def,mul_zero,zero_mul,add_zero] using
    (hh.add ((slack_limit.const_mul 12).mul_const (1+total))).add seriesLoss_limit

lemma unweight_bound :
    ∀ᶠ x : ℕ in atTop, ∀ H, H ≤ x →
      RMS H (fun h => weighted x h - series h) (seriesLoss x) →
      RMS H (weighted x) (1+total) →
      RMS H (fun h => scaled x h - series h) (allowance x) := by
  filter_upwards [remove_weights,log_large 1] with x hr hl
  intro H hh ha hb
  have hp : 0 ≤ 12*(slack x/log x) := by
    have := log_nonneg hl
    unfold slack; positivity
  have hc : RMS H (fun _ => 4/(log x)^2) (4/(log x)^2) :=
    RMS.of_abs (by positivity) (fun _ _ => le_of_eq (abs_of_nonneg (by positivity)))
  have ht : RMS H (fun h => scaled x h - weighted x h)
      (4/(log x)^2 + 12*(slack x/log x)*(1+total)) := by
    apply (hc.add (hb.smul hp)).mono
    exact fun i hi => (hr i ((mem_Icc.mp hi).2.trans hh)).trans (le_abs_self _)
  simpa only [sub_add_sub_cancel,allowance] using ht.add ha

theorem count_bound :
    ∀ᶠ x : ℕ in atTop, ∀ H, lengthOK x H →
      RMS H (fun h => scaled x h - series h) (allowance x) := by
  filter_upwards [weighted_results,unweight_bound] with x hw hr
  intro H hh
  exact hr H hh.1 (hw H hh).1 (hw H hh).2

end TupleTransfer.MeanSquare
