import Multisets.PrimeProgressions

/-!
# Logarithmic prime weights in intervals and progressions

The fixed-modulus theorem gives a uniform result for a slowly growing
cutoff by a diagonal argument. This does not supply the quantitative
logarithmic cutoff needed in §6.
-/

open Filter Topology Finset
open scoped Classical

namespace Multisets

variable {q : ℕ} [NeZero q] {a : ZMod q} {α β : ℝ}

/-- The sum of log p in a fixed class on (αx,βx], divided by x. -/
noncomputable def intervalMass {q : ℕ} (a : ZMod q) (α β x : ℝ) :=
  (∑ p ∈ classPrimes a (β*x) \ classPrimes a (α*x), Real.log p) / x

private theorem scaled_log_sum (ha : IsUnit a) (hα : 0 < α) :
    Tendsto (fun x : ℝ => (∑ p ∈ classPrimes a (α*x), Real.log p) / x)
      atTop (𝓝 (α / q.totient)) := by
  have ht := (class_log_limit a (progression_mangoldt ha)).comp
    ((tendsto_id (α := ℝ) (x := atTop)).const_mul_atTop hα)
  rw [div_eq_mul_inv]
  refine (ht.const_mul α).congr fun x => ?_
  simp only [Function.comp_apply,id_eq,← mul_div_assoc,mul_div_mul_left _ _ hα.ne']

theorem intervalMass_limit (ha : IsUnit a) (hα : 0 < α) (hab : α < β) :
    Tendsto (intervalMass a α β) atTop (𝓝 ((β-α) / q.totient)) := by
  rw [sub_div]
  refine ((scaled_log_sum ha (hα.trans hab)).sub (scaled_log_sum ha hα)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  have hs : classPrimes a (α*x) ⊆ classPrimes a (β*x) := by
    intro p hp
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    obtain ⟨pp,hu⟩ := (mem_primesTo (mul_pos hα hx).le).mp hp
    exact mem_filter.mpr ⟨(mem_primesTo (mul_pos (hα.trans hab) hx).le).mpr
      ⟨pp, hu.trans (mul_le_mul_of_nonneg_right hab.le hx.le)⟩,he⟩
  rw [intervalMass,sum_sdiff_eq_sub hs,sub_div]

/-- Indexing by k = q-1 includes all positive moduli through Q. -/
def IntervalUniform (α β x : ℝ) (Q : ℕ) (ε : ℝ) : Prop :=
  ∀ k ∈ range Q, ∀ a : (ZMod (k+1))ˣ,
    |intervalMass (a : ZMod (k+1)) α β x - (β-α)/(k+1).totient| < ε

theorem intervalUniform_eventually (hα : 0 < α) (hab : α < β) (Q : ℕ) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ x in atTop, IntervalUniform α β x Q ε := by
  unfold IntervalUniform
  rw [Filter.eventually_all_finset]
  intro k _
  rw [Filter.eventually_all]
  intro a
  simpa only [Real.dist_eq] using
    (Metric.tendsto_nhds.mp (intervalMass_limit a.isUnit hα hab) ε hε)

/-- There is a common unbounded cutoff R(x) for which the error is
eventually smaller than every inverse power of R, uniformly over all
reduced classes for all moduli up to R. No growth rate for R is claimed. -/
theorem intervalUniform_growing (hα : 0 < α) (hab : α < β) :
    ∃ R : ℝ → ℕ, Tendsto R atTop atTop ∧ ∀ D : ℕ,
      ∀ᶠ x in atTop, IntervalUniform α β x (R x) (1 / (R x : ℝ)^D) := by
  let S (x : ℝ) := (range (⌊x⌋₊+1)).filter fun k =>
    IntervalUniform α β x k (1 / (k:ℝ)^k)
  have hn (x) : (S x).Nonempty := by
    refine ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩⟩
    simp [IntervalUniform]
  let R (x) := (S x).max' (hn x)
  have ht : Tendsto R atTop atTop := by
    refine tendsto_atTop.2 fun n => ?_
    have he := intervalUniform_eventually hα hab (n+1)
      (by positivity : 0 < 1 / ((↑(n+1:ℕ)):ℝ)^(n+1))
    filter_upwards [he,tendsto_nat_floor_atTop.eventually (eventually_ge_atTop (n+1))]
      with x hx hf
    exact (Nat.le_succ n).trans (le_max' (S x) (n+1)
      (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hf),hx⟩))
  refine ⟨R,ht,fun D => ?_⟩
  filter_upwards [ht.eventually (eventually_ge_atTop D),ht.eventually (eventually_ge_atTop 1)]
    with x hD h1
  have he : IntervalUniform α β x (R x) (1 / (R x : ℝ)^(R x)) :=
    (mem_filter.mp (max'_mem (S x) (hn x))).2
  intro k hk a
  exact (he k hk a).trans_le (one_div_le_one_div_of_le
    (pow_pos (Nat.cast_pos.mpr h1) D)
    (pow_le_pow_right₀ (by exact_mod_cast h1) hD))

end Multisets
