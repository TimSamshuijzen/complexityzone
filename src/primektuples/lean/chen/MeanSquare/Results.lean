import MeanSquare.Counts

/-!
Hardy–Littlewood for almost all gaps, for the actual unweighted tuple
count. The absolute mean square uses all positive gaps, the relative
mean square and the exceptional proportion use positive even gaps only.
-/

open BitstringSieve Topology
open Finset Filter Real
noncomputable section
namespace TupleTransfer.MeanSquare

def evenGaps (H : ℕ) := (Icc 1 H).filter Even
def discrepancy (x h : ℕ) := scaled x h / series h - 1
def exceptions (x H : ℕ) (ε : ℝ) :=
  (evenGaps H).filter (fun h => ε ≤ |discrepancy x h|)

lemma even_size (H : ℕ) : #(evenGaps H) = H/2 := by
  have he : evenGaps H = (Icc 1 (H/2)).image (2 * ·) := by
    ext h
    constructor
    · intro hh
      obtain ⟨hl,hd⟩ := mem_filter.mp hh
      obtain ⟨j,rfl⟩ := even_iff_two_dvd.mp hd
      obtain ⟨_,_⟩ := mem_Icc.mp hl
      exact mem_image.mpr ⟨j,mem_Icc.mpr ⟨by omega,by omega⟩,rfl⟩
    · intro hh
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hh
      obtain ⟨_,_⟩ := mem_Icc.mp hj
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,even_two_mul j⟩
  rw [he,card_image_of_injOn (by intro i _ j _ h;exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h)]
  simp

/-- The project convention counts starts through x. The second prime may exceed x. -/
theorem hardy_littlewood_mean_square (H : ℕ → ℕ)
    (hH : ∀ᶠ x in atTop, H x ≤ x ∧ (x:ℝ) ≤ H x * (log x)^4) :
    Tendsto (fun x : ℕ =>
      (∑ h ∈ Icc 1 (H x),
        ((tupleCount {0,h} x:ℝ)*(log x)^2/x - singularSeries {0,h})^2) / (H x:ℝ))
      atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_
    (show Tendsto (fun x => allowance x ^ 2) atTop (𝓝 0) by simpa using allowance_limit.pow 2)
  filter_upwards [count_bound,hH,eventually_gt_atTop 0] with x hx hh h
  have hp := lengthOK.pos hh h
  exact (div_le_iff₀' (by positivity)).mpr (hx _ hh).le

lemma relative_bound {x H : ℕ} (hx : RMS H (fun h => scaled x h - series h) (allowance x)) :
    (∑ h ∈ evenGaps H, discrepancy x h ^ 2) / (#(evenGaps H):ℝ) ≤
      3 * (allowance x / series 2)^2 := by
  have ht := twin_pos
  by_cases hn : #(evenGaps H) = 0
  · rw [hn,Nat.cast_zero,div_zero]; positivity
  have he : (H:ℝ) ≤ 3*(#(evenGaps H):ℝ) := by
    rw [even_size] at hn ⊢
    exact_mod_cast (show H ≤ 3*(H/2) by omega)
  rw [div_le_iff₀ (by positivity)]
  have hs : ∑ h ∈ evenGaps H, discrepancy x h ^ 2 * series 2 ^ 2 ≤
      energy H (fun h => scaled x h - series h) := by
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (filter_subset Even (Icc 1 H)) (fun _ _ _ => sq_nonneg _))
    apply sum_le_sum
    intro h hh
    obtain ⟨ha,hb⟩ := mem_filter.mp hh
    have hu := twin_le (mem_Icc.mp ha).1 hb
    have hv := ht.trans_le hu
    calc
      _ ≤ discrepancy x h ^ 2 * series h ^ 2 := by gcongr
      _ = _ := by
        rw [← mul_pow,discrepancy,sub_mul,div_mul_cancel₀ _ hv.ne',one_mul]
  rw [← sum_mul] at hs
  have hu := hs.trans (hx.le.trans (mul_le_mul_of_nonneg_right he (sq_nonneg _)))
  rw [div_pow]
  field_simp
  linarith only [hu]

/-- Mean square of the *relative* error, normalized by the number of even gaps. -/
theorem relative_mean_square (H : ℕ → ℕ)
    (hH : ∀ᶠ x in atTop, H x ≤ x ∧ (x:ℝ) ≤ H x * (log x)^4) :
    Tendsto (fun x : ℕ =>
      (∑ h ∈ evenGaps (H x), ((tupleCount {0,h} x:ℝ)*(log x)^2/x /
        singularSeries {0,h} - 1)^2) / (#(evenGaps (H x)):ℝ)) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_
    (show Tendsto (fun x => 3*(allowance x/series 2)^2) atTop (𝓝 0) by
      simpa using ((allowance_limit.div_const (series 2)).pow 2).const_mul 3)
  filter_upwards [count_bound,hH] with x hx hh
  exact relative_bound (hx _ hh)

lemma markov (x H : ℕ) {ε : ℝ} (he : 0 < ε) :
    (#(exceptions x H ε):ℝ) / #(evenGaps H) ≤
      ((∑ h ∈ evenGaps H, discrepancy x h ^ 2) / (#(evenGaps H):ℝ)) / ε^2 := by
  rw [le_div_iff₀ (by positivity),div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [← nsmul_eq_mul,← sum_const]
  refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg
    (filter_subset _ _) fun _ _ _ => sq_nonneg _)
  intro h hh
  rw [← sq_abs (discrepancy x h)]
  exact pow_le_pow_left₀ he.le (mem_filter.mp hh).2 2

/-- For every positive tolerance, the exceptional fraction of even gaps tends to zero. -/
theorem almost_all_even (H : ℕ → ℕ)
    (hH : ∀ᶠ x in atTop, H x ≤ x ∧ (x:ℝ) ≤ H x * (log x)^4) {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun x => (#(exceptions x (H x) ε):ℝ) / #(evenGaps (H x))) atTop (𝓝 0) := by
  have ht := (relative_mean_square H hH).div_const (ε^2)
  rw [zero_div] at ht
  exact squeeze_zero (fun _ => by positivity) (fun x => markov x (H x) he) ht

lemma full_length : ∀ᶠ x : ℕ in atTop, x ≤ x ∧ (x:ℝ) ≤ x*(log x)^4 := by
  filter_upwards [log_large 1] with x hx
  exact ⟨le_rfl,le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ hx)⟩

theorem full_mean_square :
    Tendsto (fun x : ℕ => (∑ h ∈ Icc 1 x,
      ((tupleCount {0,h} x:ℝ)*(log x)^2/x - singularSeries {0,h})^2) / (x:ℝ))
      atTop (𝓝 0) := hardy_littlewood_mean_square id full_length

end TupleTransfer.MeanSquare
