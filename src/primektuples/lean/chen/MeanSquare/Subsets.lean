import MeanSquare.Exceptions

/-! Any sufficiently large selection of the even gaps obeys the same
relative mean-square rate, uniformly in how the selection was made. -/

open BitstringSieve Topology
open Finset Filter Real
noncomputable section
namespace TupleTransfer.MeanSquare

private lemma crude_relative {x h : ℕ} (hx : 0 < x) (hl : 1 ≤ log x) (hh : h ∈ evenGaps x) :
    |discrepancy x h| ≤ (2/series 2 + 1)*(log x)^2 := by
  obtain ⟨hu,hv⟩ := mem_filter.mp hh
  have ht := twin_le (mem_Icc.mp hu).1 hv
  have hp := twin_pos
  have hn := hp.trans_le ht
  have hc : (tupleCount {0,h} x:ℝ) ≤ 2*x := by
    have hg : tupleCount {0,h} x ≤ #(range (x+1)) := card_filter_le _ _
    rw [card_range] at hg
    exact_mod_cast (show tupleCount {0,h} x ≤ 2*x by omega)
  have he : scaled x h ≤ 2*(log x)^2 := by
    rw [scaled,div_le_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_right hc (sq_nonneg _)).trans_eq (by ring)
  have ha : 0 ≤ scaled x h := by unfold scaled; positivity
  have hb := div_le_div₀ (ha.trans he) he hp ht
  rw [discrepancy]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (div_nonneg ha hn.le),abs_one]
  rw [div_eq_mul_inv (2*(log x)^2)] at hb
  rw [div_eq_mul_inv 2]
  linarith only [hb,one_le_pow₀ (n:=2) hl]

theorem subset_rate :
    ∃ C : ℝ, 0 < C ∧ ∀ A : ℕ, ∀ᶠ x : ℕ in atTop, ∀ S : Finset ℕ,
      S ⊆ evenGaps x → (x:ℝ) ≤ #S*(log x)^A →
      (∑ h ∈ S, discrepancy x h ^ 2) / (#S:ℝ) ≤ C*(log (log x)/log x)^2 := by
  let c := 96 + 7/series 2
  let d := 2/series 2 + 1
  have hs := twin_pos
  have hc : 0 < c := by unfold c;positivity
  have hd : 0 < d := by unfold d;positivity
  refine ⟨c^2+d^2,by positivity,fun A => ?_⟩
  filter_upwards [subset_exceptions A 6,log_large 1,eventually_gt_atTop 0,
    log_limit.eventually (tendsto_log_atTop.eventually_ge_atTop 1)] with x he hl hx hu
  intro S hS ht
  have hn : (0:ℝ) < #S := by
    by_contra! h
    rw [le_antisymm h (Nat.cast_nonneg _),zero_mul] at ht
    exact (not_le_of_gt (by exact_mod_cast hx : (0:ℝ) < x)) ht
  change 1 ≤ log (log x) at hu
  let q := log (log x)/log x
  let T := {h ∈ S | tolerance x ≤ |discrepancy x h|}
  have hp : 0 < log x := by linarith
  have hh : (#T:ℝ)*(d*(log x)^2)^2 ≤ (#S:ℝ)*(d^2*q^2) := by
    have hq : 1/log x ≤ q := div_le_div_of_nonneg_right hu hp.le
    calc
      _ = (#T:ℝ)*(log x)^6 * (d^2*(1/log x)^2) := by field_simp
      _ ≤ _ := by
        have h1 : (#T:ℝ)*(log x)^6 ≤ #S := he S hS ht
        gcongr
  rw [div_le_iff₀ hn]
  have hi (h : ℕ) (hmem : h ∈ S) :
      discrepancy x h ^ 2 ≤ (tolerance x)^2 +
        (if tolerance x ≤ |discrepancy x h| then (d*(log x)^2)^2 else 0) := by
    rw [← sq_abs (discrepancy x h)]
    split_ifs with hbad
    · exact le_add_of_nonneg_of_le (sq_nonneg _)
        (pow_le_pow_left₀ (abs_nonneg _) (crude_relative hx hl (hS hmem)) 2)
    exact le_add_of_le_of_nonneg (pow_le_pow_left₀ (abs_nonneg _) (le_of_not_ge hbad) 2) le_rfl
  refine (sum_le_sum hi).trans ?_
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  change (#S:ℝ)*(c*q)^2+(#T:ℝ)*(d*(log x)^2)^2 ≤ (c^2+d^2)*q^2*#S
  linarith only [hh]

theorem subset_mean_square (A : ℕ) (S : ℕ → Finset ℕ)
    (hS : ∀ᶠ x in atTop, S x ⊆ evenGaps x ∧ (x:ℝ) ≤ #(S x)*(log x)^A) :
    Tendsto (fun x : ℕ =>
      (∑ h ∈ S x, ((tupleCount {0,h} x:ℝ)*(log x)^2/x / singularSeries {0,h} - 1)^2) /
      (#(S x):ℝ)) atTop (𝓝 0) := by
  obtain ⟨C,_,hc⟩ := subset_rate
  have ht : Tendsto (fun t : ℝ => log t/t) atTop (nhds 0) := by
    simpa using (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1)).tendsto_div_nhds_zero
  have hu := ((ht.comp log_limit).pow 2).const_mul C
  rw [zero_pow (by decide : 2 ≠ 0),mul_zero] at hu
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ hu
  filter_upwards [hc A,hS] with x hx hs
  exact hx _ hs.1 hs.2

end TupleTransfer.MeanSquare
