import TupleTransfer.Diagonal

/-!
# Returning to the unperturbed pattern

The arithmetic mean and the independent count have the correct limit.
Two equivalent remainder estimates for a fixed pattern now follow. One
is a comparison with the mean, the other uses only centered products of
order at least two. A one-sided bound on a subsequence suffices for
infinitude.
-/

open Filter Topology Finset BitstringSieve
open scoped Classical

namespace TupleTransfer

variable {H : Finset ℕ} {a : ℕ} {d : ℕ → ℕ}

theorem hardyLittlewood_iff_normalized (hadm : Admissible H) :
    HardyLittlewood H ↔ Tendsto (normalized H) atTop (𝓝 (singularSeries H)) := by
  have hs := (singularSeries_pos hadm).ne'
  have he (x : ℕ) :
      (tupleCount H x:ℝ) / (singularSeries H * x / Real.log x ^ H.card) =
        normalized H x / singularSeries H := by
    rw [normalized,div_div_eq_mul_div]
    ring
  unfold HardyLittlewood
  simp_rw [he]
  constructor
  · intro ht
    simpa only [one_mul,div_mul_cancel₀ _ hs] using ht.mul_const (singularSeries H)
  intro ht
  simpa only [div_self hs] using ht.div_const (singularSeries H)

private theorem difference_iff {f g : ℕ → ℝ} {c : ℝ} (hg : Tendsto g atTop (𝓝 c)) :
    Tendsto f atTop (𝓝 c) ↔ Tendsto (fun x => f x - g x) atTop (𝓝 0) := by
  constructor
  · intro hf
    simpa only [sub_self] using hf.sub hg
  intro he
  simpa only [zero_add,sub_add_cancel] using he.add hg

/-- The all-zero displacement is a specified member of every box. -/
theorem hardyLittlewood_iff_average (hd : Slow d) (hadm : Admissible H) (ha : a ∈ H) :
    HardyLittlewood H ↔ Tendsto (fun x =>
      normalized H x - average H a (primorial (d x)) (d x+1) x) atTop (𝓝 0) :=
  (hardyLittlewood_iff_normalized hadm).trans (difference_iff (averaged_hardyLittlewood hd ha))

theorem correction_eq (H : Finset ℕ) (d : ℕ → ℕ) (x : ℕ) :
    correction H (d x) (d x+1) x = normalized H x - baseline H (d x) (d x+1) x := by
  rw [decomposition H (d x) x (Nat.succ_pos (d x)),add_sub_cancel_left]

theorem hardyLittlewood_iff_correction (hd : Slow d) (hadm : Admissible H) :
    HardyLittlewood H ↔
      Tendsto (fun x => correction H (d x) (d x+1) x) atTop (𝓝 0) := by
  simp_rw [correction_eq]
  exact (hardyLittlewood_iff_normalized hadm).trans (difference_iff (baseline_limit hd H))

theorem hardyLittlewood_singleton (a : ℕ) : HardyLittlewood {a} := by
  have ha : Admissible {a} := by
    intro p hp
    rw [nu_singleton]
    exact hp.one_lt
  apply (hardyLittlewood_iff_correction slow_ceiling ha).mpr
  simp [correction,aggregate,interaction_small (H := {a}) (by simp)]

theorem pair_correction {c : ℕ} (hac : a ≠ c) (z b x : ℕ) :
    correction {a,c} z b x = aggregate {a,c} z b x
      (fun s => ∑ n ∈ s, deviation s a n * deviation s c n) := by
  unfold correction
  congr 1
  funext s
  exact interaction_pair hac s

theorem twins_iff_covariance (hd : Slow d) :
    HardyLittlewood {0,2} ↔ Tendsto (fun x => aggregate {0,2} (d x) (d x+1) x
      (fun s => ∑ n ∈ s, deviation s 0 n * deviation s 2 n)) atTop (𝓝 0) := by
  rw [hardyLittlewood_iff_correction hd twins_admissible]
  simp_rw [pair_correction (by decide : (0:ℕ) ≠ 2)]

theorem finite_count_bound (hf : ¬ InfinitelyManyPrimeTuples H) :
    ∃ B, ∀ x, tupleCount H x ≤ B := by
  unfold InfinitelyManyPrimeTuples at hf
  push_neg at hf
  obtain ⟨B,hB⟩ := hf
  refine ⟨B,fun x => ?_⟩
  have hs : ((range (x+1)).filter fun n => ∀ h ∈ H, (n+h).Prime) ⊆ range B := by
    intro n hn
    rw [mem_range]
    by_contra! h
    obtain ⟨a,ha,hp⟩ := hB n h
    exact hp ((mem_filter.mp hn).2 a ha)
  simpa only [tupleCount,card_range] using card_le_card hs

theorem normalized_of_finite (hf : ¬ InfinitelyManyPrimeTuples H) :
    Tendsto (normalized H) atTop (𝓝 0) := by
  obtain ⟨B,hb⟩ := finite_count_bound hf
  have ht : Tendsto (fun x : ℕ => Real.log x ^ H.card / x) atTop (𝓝 0) := by
    simpa using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 H.card one_ne_zero).comp
      tendsto_natCast_atTop_atTop
  have hu := ht.const_mul (B:ℝ)
  rw [mul_zero] at hu
  refine squeeze_zero' ?_ ?_ hu
  · filter_upwards [eventually_ge_atTop 1] with x hx
    have hl := Real.log_nonneg (by exact_mod_cast hx : (1:ℝ) ≤ x)
    unfold normalized
    positivity
  filter_upwards [eventually_ge_atTop 1] with x hx
  have hl := Real.log_nonneg (by exact_mod_cast hx : (1:ℝ) ≤ x)
  rw [normalized,mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hb x)) (by positivity)

/-- If fixed tuples run out, the signed correction must cancel the entire main term. -/
theorem correction_of_finite (hd : Slow d) (hf : ¬ InfinitelyManyPrimeTuples H) :
    Tendsto (fun x => correction H (d x) (d x+1) x) atTop (𝓝 (-singularSeries H)) := by
  simp_rw [correction_eq]
  simpa only [zero_sub] using (normalized_of_finite hf).sub (baseline_limit hd H)

theorem windowSupply_of_correction (hd : Slow d) {ε : ℝ} (hε : 0 < ε)
    (hc : ∃ᶠ x in atTop, ε - singularSeries H ≤ correction H (d x) (d x+1) x) :
    WindowSupply H := by
  apply windowSupply_of_infinitelyMany
  by_contra hf
  exact hc ((correction_of_finite hd hf).eventually_lt_const
    (by linarith : -singularSeries H < ε - singularSeries H) |>.mono fun _ h => not_le.mpr h)

end TupleTransfer
