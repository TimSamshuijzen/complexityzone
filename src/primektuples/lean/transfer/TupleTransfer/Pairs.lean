import TupleTransfer.Reduction

/-!
# An explicit average over positive multiples for pairs

After removing the zero displacement, none of the terms in the twin
example counts pairs of gap two. The limit still equals twice the twin
constant of BitstringSieve.
-/

open Filter Topology Finset BitstringSieve
open scoped Classical

namespace TupleTransfer

variable {a c : ℕ} {d : ℕ → ℕ}

theorem pair_average (hac : a ≠ c) (q b x : ℕ) :
    average {a,c} a q b x =
      (∑ j ∈ range (choices q b x), normalized {a,c+q*j} x) / choices q b x := by
  let H : Finset ℕ := {a,c}
  have he : H.erase a = {c} := by simp [H,hac]
  let i : ↥(H.erase a) := ⟨c,by simp [he]⟩
  have hi (h : ↥(H.erase a)) : h = i := by
    apply Subtype.ext
    change h.val = c
    simpa only [he,mem_singleton] using h.property
  have hp (j : ℕ) : pattern H a q (fun _ => j) = {a,c+q*j} := by
    have hs : (univ : Finset ↥(H.erase a)) = {i} := by
      ext h
      simp [hi h]
    rw [pattern,hs,image_singleton]
    rfl
  change average H a q b x = _
  rw [average,shifts_card,he,card_singleton,pow_one]
  congr 1
  symm
  apply sum_bij (fun j _ => (fun _ => j : Displacement H a))
  · intro j hj
    exact Fintype.mem_piFinset.mpr fun _ => hj
  · intro j _ k _ hjk
    exact congrFun hjk i
  · intro t ht
    exact ⟨t i,Fintype.mem_piFinset.mp ht i,funext fun h => congrArg t (hi h).symm⟩
  intro j _
  rw [hp]

/-- Even the trivial bound for the unshifted count suffices to discard it. -/
theorem single_contribution (hd : Slow d) (H : Finset ℕ) :
    Tendsto (fun x => normalized H x / choices (primorial (d x)) (d x+1) x)
      atTop (𝓝 0) := by
  have ht := (hd.log_over_choices H.card).const_mul 2
  rw [mul_zero] at ht
  refine squeeze_zero' ?_ ?_ ht
  · filter_upwards [eventually_ge_atTop 1] with x hx
    have hl := Real.log_nonneg (by exact_mod_cast hx : (1:ℝ) ≤ x)
    unfold normalized
    positivity
  filter_upwards [eventually_ge_atTop 1] with x hx
  have hx' : (1:ℝ) ≤ x := by exact_mod_cast hx
  have hl := Real.log_nonneg hx'
  have hb : (tupleCount H x:ℝ) / x ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have hc : tupleCount H x ≤ x+1 := by
      unfold tupleCount
      exact (card_filter_le _ _).trans (card_range _).le
    exact_mod_cast (show tupleCount H x ≤ 2*x by omega)
  rw [normalized,show (tupleCount H x:ℝ) * Real.log x ^ H.card / x =
    (tupleCount H x:ℝ) / x * Real.log x ^ H.card by ring,mul_div_assoc]
  exact mul_le_mul_of_nonneg_right hb (by positivity)

noncomputable def positivePairMean (a c q b x : ℕ) :=
  (∑ j ∈ range (x / (b*q)), normalized {a,c+q*(j+1)} x) / (↑(x / (b*q) : ℕ) : ℝ)

private theorem remove_first (f : ℕ → ℝ) (N : ℕ) :
    ((∑ j ∈ range (N+1), f j) / ↑(N+1:ℕ) - f 0 / ↑(N+1:ℕ)) /
      (1-1/↑(N+1:ℕ)) = (∑ j ∈ range N, f (j+1)) / N := by
  rw [sum_range_succ',← sub_div,add_sub_cancel_right]
  have he : 1-1/(↑(N+1:ℕ):ℝ) = N/(↑(N+1:ℕ):ℝ) := by
    push_cast
    field_simp
  rw [he,div_div_div_cancel_right₀ (by positivity)]

theorem positive_pair_limit (hd : Slow d) (hac : a ≠ c) :
    Tendsto (fun x => positivePairMean a c (primorial (d x)) (d x+1) x)
      atTop (𝓝 (singularSeries {a,c})) := by
  have hw := ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hd.choices_grow).const_div_atTop 1
  have hw' := (tendsto_const_nhds (x := (1:ℝ))).sub hw
  rw [sub_zero] at hw'
  have ht := ((averaged_hardyLittlewood hd (show a ∈ ({a,c}:Finset ℕ) by simp)).sub
    (single_contribution hd {a,c})).div hw' one_ne_zero
  rw [sub_zero,div_one] at ht
  refine ht.congr (fun x => ?_)
  simp only [Pi.div_apply,Pi.sub_apply,Function.comp_apply,pair_average hac,choices,
    positivePairMean]
  simpa only [mul_zero,add_zero] using remove_first
    (fun j => normalized {a,c+primorial (d x)*j} x) (x / ((d x+1)*primorial (d x)))

theorem shifted_twins :
    Tendsto (fun x => positivePairMean 0 2 (primorial (ceiling x)) (ceiling x+1) x)
      atTop (𝓝 (2 * twinConstant)) := by
  rw [← singularSeries_twin]
  exact positive_pair_limit slow_ceiling (by decide)

end TupleTransfer
