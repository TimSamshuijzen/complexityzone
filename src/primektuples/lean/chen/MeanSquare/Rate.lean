import MeanSquare.Results

/-!
Quantitative form. In the tail multiply each mass by the fourth root of
its squarefree modulus. The new local majorant is still summable.
-/

open BitstringSieve
open Finset Filter Real
noncomputable section
namespace TupleTransfer.MeanSquare

private def larger (p : ℕ) := 6 / (p:ℝ)^(5/4:ℝ)
def cap := exp (∑' p, larger p)

lemma cap_pos : 0 < cap := Real.exp_pos _

private lemma mass_bound (R : ℕ) :
    ∑ s ∈ family R, (D s:ℝ)^(1/4:ℝ) * mass s ≤ cap := by
  have hc : Summable larger := by
    unfold larger
    simpa only [mul_one_div] using
      (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ) < 5/4)).mul_left 6
  have hn (p : ℕ) : 0 ≤ larger p := by unfold larger; positivity
  calc
    _ = ∑ s ∈ family R, ∏ p ∈ s, larger p := by
      refine sum_congr rfl fun s hs => ?_
      rw [D,Nat.cast_prod,← Real.finsetProd_rpow _ _ (by intros; positivity),mass,← prod_mul_distrib]
      refine prod_congr rfl fun p hp => ?_
      have ht : (0:ℝ) < p := by exact_mod_cast ((mem_family.mp hs).1 _ hp).pos
      rw [cost,larger, show (3/2:ℝ) = 1/4+5/4 by norm_num,Real.rpow_add ht]
      field_simp
    _ ≤ ∑ s ∈ (primes R).powerset, ∏ p ∈ s, larger p :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ =>
        prod_nonneg fun p _ => hn p
    _ = ∏ p ∈ primes R, (1+larger p) := (prod_one_add _).symm
    _ ≤ exp (∑ p ∈ primes R, larger p) := by
      rw [Real.exp_sum]
      exact Finset.prod_le_prod (fun p _ => add_nonneg zero_le_one (hn p)) fun p _ =>
        by rw [add_comm]; exact add_one_le_exp _
    _ ≤ cap := exp_le_exp.mpr (hc.sum_le_tsum _ (fun p _ => hn p))

lemma tail_rate_at {L : ℝ} (h : 0 < L) :
    total - budget (radius L) ≤ cap/(L)^4 := by
  rw [sub_le_iff_le_add]
  apply ciSup_le
  intro R
  let T := max R (radius L)
  have he : budget R ≤ budget T :=
    sum_le_sum_of_subset_of_nonneg (sub_family (le_max_left _ _)) fun s _ _ => mass_nonneg s
  apply he.trans
  rw [← sub_le_iff_le_add,budget,budget,← sum_sdiff_eq_sub (sub_family
    (show radius L ≤ T from le_max_right _ _)),le_div_iff₀ (by positivity),sum_mul]
  refine le_trans (sum_le_sum ?_) ((sum_le_sum_of_subset_of_nonneg
    (sdiff_subset (s:=family T) (t:=family (radius L))) (fun s _ _ =>
       mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (mass_nonneg s))).trans (mass_bound T))
  intro s hs
  obtain ⟨ha,hb⟩ := mem_sdiff.mp hs
  have hD : (L)^16 < D s := (Nat.floor_lt (by positivity)).mp
    (lt_of_not_ge (fun he => hb (mem_family.mpr ⟨(mem_family.mp ha).1,he⟩)))
  rw [mul_comm]
  apply mul_le_mul_of_nonneg_right _ (mass_nonneg _)
  apply le_of_pow_le_pow_left₀ (n:=4) (by decide) (by positivity)
  rw [← pow_mul,← Real.rpow_mul_natCast (by positivity),
    show (1/4:ℝ)*↑(4:ℕ) = 1 by norm_num,Real.rpow_one]
  exact hD.le

private lemma tail_rate {N : ℕ} (h : 0 < log N) :
    total - budget (cutoff N) ≤ cap/(log N)^4 := tail_rate_at h

lemma allowance_rate :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop, allowance x ≤ C*(log (log x)/log x) := by
  have hT : 0 ≤ total := (approx_bound 1 1).nn
  have hc := cap_pos
  refine ⟨4+96*(1+total)+8000+2+cap,by positivity,?_⟩
  filter_upwards [log_large 1,log_limit.eventually (tendsto_log_atTop.eventually_ge_atTop 1),
    eventually_gt_atTop 0] with x hx hd hp
  change 1 ≤ log (log x) at hd
  have hx' : 0 < log x := by linarith
  have hu : log x ≤ log (2*x:ℕ) := log_le_log (by positivity)
    (by exact_mod_cast (show x ≤ 2*x by omega))
  have hv := hx.trans hu
  have h0 := hx'.trans_le hu
  have h1 {a b : ℝ} (ha : 0 ≤ a) (hb : log x ≤ b) :
      a/b ≤ a*(log (log x)/log x) := by
    rw [← mul_div_assoc]
    exact div_le_div₀ (by positivity) (le_mul_of_one_le_right ha hd) hx' hb
  have h2 : 12*(slack x/log x)*(1+total) ≤ 96*(1+total)*(log (log x)/log x) := by
    unfold slack
    field_simp
    nlinarith
  unfold allowance seriesLoss loss
  linarith only [h1 (a:=4) (by norm_num) (le_self_pow₀ hx (by decide : 2 ≠ 0)),
    h2,h1 (a:=8000) (by norm_num) hu,
    h1 (a:=2) (by norm_num) (hu.trans (le_self_pow₀ hv (by decide : 68 ≠ 0))),
    (tail_rate h0).trans (h1 hc.le (hu.trans (le_self_pow₀ hv (by decide : 4 ≠ 0))))]

/-- A single constant and a single eventual threshold work simultaneously
for all lengths in the stated interval. -/
theorem relative_rate :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop, ∀ H : ℕ, H ≤ x → (x:ℝ) ≤ H*(log x)^4 →
      (∑ h ∈ evenGaps H, ((tupleCount {0,h} x:ℝ)*(log x)^2/x /
        singularSeries {0,h} - 1)^2) / (#(evenGaps H):ℝ) ≤ C*(log (log x)/log x)^2 := by
  obtain ⟨C,hc,ht⟩ := allowance_rate
  have hs := twin_pos
  refine ⟨3*(C/series 2)^2,by positivity,?_⟩
  filter_upwards [count_bound,ht] with x hx hu
  intro H hh hl
  have he := hx H ⟨hh,hl⟩
  apply (relative_bound he).trans
  have hn := he.nn
  calc
    _ ≤ 3*(C*(log (log x)/log x)/series 2)^2 := by gcongr
    _ = _ := by ring

/-- Both the allowed relative error and the exceptional proportion can
shrink with x. The constant and threshold are independent of H. -/
theorem exception_rate :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop, ∀ H : ℕ, H ≤ x → (x:ℝ) ≤ H*(log x)^4 →
      (#(exceptions x H √(log (log x)/log x)):ℝ) / #(evenGaps H) ≤
        C*(log (log x)/log x) := by
  obtain ⟨C,hc,ht⟩ := relative_rate
  refine ⟨C,hc,?_⟩
  filter_upwards [ht,log_large 2] with x hx hl
  intro H hh hu
  have hp : 0 < log (log x)/log x :=
    div_pos (log_pos (by linarith)) (by linarith)
  apply (markov x H (Real.sqrt_pos.mpr hp)).trans
  rw [Real.sq_sqrt hp.le,div_le_iff₀ hp, mul_assoc, ← sq]
  exact hx H hh hu

end TupleTransfer.MeanSquare
