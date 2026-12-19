import MeanSquare.Lengths

/-!
The approximation of the two log weights has an exceptional set smaller
than every fixed inverse log power. Outside it the relative error for
unweighted pairs is O(log log x / log x).
-/

open Finset Filter Real
noncomputable section
namespace TupleTransfer.MeanSquare

def tolerance (x : ℕ) := (96 + 7/series 2)*(log (log x)/log x)

lemma tolerance_limit : Tendsto tolerance atTop (nhds 0) := by
  have ht : Tendsto (fun t : ℝ => log t/t) atTop (nhds 0) := by
    simpa using (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1)).tendsto_div_nhds_zero
  unfold tolerance
  simpa only [Function.comp_def,mul_zero] using
    (ht.comp log_limit).const_mul (96+7/series 2)

private lemma good_gap :
    ∀ᶠ x : ℕ in atTop, ∀ h ∈ evenGaps x, |weighted x h - series h| ≤ 1/log x →
      |discrepancy x h| < tolerance x := by
  filter_upwards [remove_weights,log_large 1,
    log_limit.eventually (tendsto_log_atTop.eventually_ge_atTop 1),
    slack_limit.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/12))]
    with x hx hl hd hs
  intro h hh he
  obtain ⟨hu,hv⟩ := mem_filter.mp hh
  have ht := twin_le (mem_Icc.mp hu).1 hv
  have ht0 := twin_pos
  have ht1 := ht0.trans_le ht
  change 1 ≤ log (log x) at hd
  have hp : 0 < log x := by linarith
  let d := log (log x)/log x
  let p := 12*(slack x/log x)
  have hp0 : 0 ≤ p := by unfold p slack; positivity
  have hp1 : p ≤ 1 := by unfold p;linarith
  have hd0 : 0 < d := by unfold d; positivity
  have hp2 : p ≤ 96*d := by
    unfold p slack d
    field_simp
    linarith
  have h1 : 1/log x ≤ d := div_le_div_of_nonneg_right hd hp.le
  have h2 : 4/(log x)^2 ≤ 4*d := by
    apply le_trans _ (mul_le_mul_of_nonneg_left h1 zero_le_four)
    field_simp
    linarith
  have h3 : weighted x h ≤ series h + d := by linarith [(le_abs_self _).trans (he.trans h1)]
  have he' : |scaled x h - series h| ≤ 6*d + 96*d*series h := by
    refine (abs_sub_le _ (weighted x h) _).trans ?_
    have hr := hx h (mem_Icc.mp hu).2
    change _ ≤ _ + p*weighted x h at hr
    linarith only [hr,h2,he.trans h1,mul_le_mul_of_nonneg_left h3 hp0,
      mul_le_mul_of_nonneg_right hp1 hd0.le,mul_le_mul_of_nonneg_right hp2 ht1.le]
  have hw : 7*d ≤ (7/series 2)*d*series h := by
    have hn := mul_le_mul_of_nonneg_left ht (mul_nonneg
      (div_nonneg (by norm_num : (0:ℝ) ≤ 7) ht0.le) hd0.le)
    rw [mul_right_comm _ d (series 2),div_mul_cancel₀ _ ht0.ne'] at hn
    exact hn
  rw [discrepancy,div_sub_one ht1.ne',abs_div,abs_of_pos ht1,div_lt_iff₀ ht1]
  change _ < (96+7/series 2)*d*series h
  linarith only [he',hw,hd0]

/-- At one tolerance tending to zero, the number of exceptions is at
most x/log^B x for every fixed B, with threshold depending on B. -/
theorem exceptions_power (B : ℕ) :
    ∀ᶠ x : ℕ in atTop, (#(exceptions x x (tolerance x)):ℝ)*(log x)^B ≤ x := by
  filter_upwards [good_gap,weighted_power (B+2) (by omega),log_large (16002+cap),
    log_large 1,eventually_gt_atTop 0] with x hg hw hc hl hx
  let D := log x
  have hd : 0 < D := zero_lt_one.trans_le hl
  have ha : D ≤ log (2*x:ℕ) := log_le_log (by positivity)
    (by exact_mod_cast (show x ≤ 2*x by omega))
  have hs : D^(B+2) ≤ scale (B+2) x := pow_le_pow_left₀ hd.le ha _
  have hs' := (one_le_pow₀ hl).trans hs
  have he := hw x le_rfl (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ hs'))
  have hb : saving (scale (B+2) x) ≤ 1/D^(B+1) := by
    have := cap_pos
    exact (div_le_div₀ hd.le hc (by positivity) hs).trans_eq (by rw [pow_succ D (B+1)];field_simp)
  let T := exceptions x x (tolerance x)
  have hT : T ⊆ Icc 1 x := fun i hi => (mem_filter.mp (mem_filter.mp hi).1).1
  have hm : (#T:ℝ)*(1/D)^2 ≤ energy x (fun h => weighted x h - series h) := by
    rw [← nsmul_eq_mul,← sum_const]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg hT (fun _ _ _ => sq_nonneg _))
    apply sum_le_sum
    intro i hi
    obtain ⟨hi,hb'⟩ := mem_filter.mp hi
    have hi' : 1/D < |weighted x i-series i| :=
      lt_of_not_ge (fun h => (not_lt_of_ge hb') (hg i hi h))
    rw [← sq_abs (weighted x i-series i)]
    exact pow_le_pow_left₀ (by positivity) hi'.le 2
  have hu := hm.trans (he.weaken hb).le
  have h1 : (#T:ℝ)*D^(2*B) ≤ x := by
    rw [pow_succ D B] at hu
    rw [mul_comm 2 B,pow_mul]
    field_simp at hu
    exact hu
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl (by omega : B ≤ 2*B))
    (Nat.cast_nonneg T.card)).trans h1

/-- The good gaps can be selected in a single pass through [1,x]. Even
an x-dependent subset chosen after seeing all the counts obeys this
bound if it has enough elements. -/
theorem subset_exceptions (A B : ℕ) :
    ∀ᶠ x : ℕ in atTop, ∀ S : Finset ℕ, S ⊆ evenGaps x → (x:ℝ) ≤ #S*(log x)^A →
      (#{h ∈ S | tolerance x ≤ |discrepancy x h|}:ℝ)*(log x)^B ≤ #S := by
  filter_upwards [exceptions_power (B+A),log_large 1] with x he hl
  intro S hs hh
  have hp : 0 < log x := by linarith
  have hu : {h ∈ S | tolerance x ≤ |discrepancy x h|} ⊆ exceptions x x (tolerance x) :=
    filter_subset_filter _ hs
  rw [pow_add,← mul_assoc] at he
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hu)) (by positivity)).trans
    ((mul_le_mul_iff_left₀ (by positivity : 0 < (log x)^A)).mp (he.trans hh))

/-- The same shrinking tolerance and any fixed inverse-log exceptional
fraction work simultaneously for every allowed length. -/
theorem window_exceptions (A B : ℕ) :
    ∀ᶠ x : ℕ in atTop, ∀ H : ℕ, H ≤ x → (x:ℝ) ≤ H*(log x)^A →
      (#(exceptions x H (tolerance x)):ℝ)*(log x)^B ≤ #(evenGaps H) := by
  filter_upwards [subset_exceptions (A+1) B,log_large 3] with x he hl
  intro H hh ht
  by_cases hn : #(evenGaps H) = 0
  · have hs : evenGaps H = ∅ := card_eq_zero.mp hn
    simp [exceptions,hs]
  have hu : (H:ℝ) ≤ 3*(#(evenGaps H):ℝ) := by
    rw [even_size] at hn ⊢
    exact_mod_cast (show H ≤ 3*(H/2) by omega)
  apply he (evenGaps H) (filter_subset_filter _ (Icc_subset_Icc_right hh))
  apply ht.trans
  rw [pow_succ,mul_comm ((log x)^A) (log x),← mul_assoc,mul_comm (#(evenGaps H):ℝ)]
  have hp : 0 < log x := by linarith
  exact mul_le_mul_of_nonneg_right
    (hu.trans (mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg _))) (by positivity)

end TupleTransfer.MeanSquare
