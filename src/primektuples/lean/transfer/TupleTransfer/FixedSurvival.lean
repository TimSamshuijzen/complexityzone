import TupleTransfer.ExceptionTest

/-!
# The exceptional-prime criterion for fixed patterns

In dimension two start at x^(1/5). The gain from the 12% lower
bound and the factor 45 in the class estimate leaves a strict
margin in the final comparison.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower

noncomputable section

variable {H : Finset ℕ}

def fifth := powerCut (fun _ => 1/5)

theorem fifth_depth : LogDepth fifth (1/5) :=
  powerCut_depth tendsto_const_nhds (by norm_num)

/-- A finite lower bound at the requested cutoff, with the remaining
error displayed explicitly. -/
theorem pair_survival (ha : Admissible H) (hk : H.card = 2) :
    ∀ᶠ x in atTop, ∀ A : ℝ, 0 ≤ A →
      ((3/25) * keep A (rho H (fifth x)) (rho H (nearRoot x)) -
        90 * exceptionalMass H x (fifth x) (nearRoot x) A) *
        ((x+1:ℝ) * rho H (fifth x)) ≤ roughCount H (nearRoot x) x := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (pair_late_classes ha hk)
  filter_upwards [pair_fifth ha hk fifth_depth,nearRoot_le,
    before_near fifth_depth (by norm_num) (by norm_num),
    (cut_grows fifth_depth (by norm_num)).eventually (eventually_ge_atTop N)]
    with x h₁ h₂ h₃ h₄
  intro A hA
  have hh := survivor_lower ha hA (by norm_num) h₃ h₂ (fun i hi => hN i (h₄.trans hi))
  rw [hk,Nat.cast_ofNat] at hh
  have he := mul_le_mul_of_nonneg_left h₁
    (show 0 ≤ keep A (rho H (fifth x)) (rho H (nearRoot x)) from (exp_pos _).le)
  linarith only [hh,he]

theorem pairs_of_rare (ha : Admissible H) (hk : H.card = 2)
    (hr : ∃ᶠ x in atTop, rareLosses H fifth 1000 x) : InfinitelyManyPrimeTuples H := by
  refine infinitelyMany_of_rare ha fifth_depth (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (pair_late_classes ha hk) (pair_fifth ha hk fifth_depth) ?_ hr
  have he : mainTerm H (1/5) = (25/4) * prediction H := by
    rw [← half_main,mainTerm,mainTerm,hk]
    ring
  rw [he,hk,Nat.cast_ofNat]
  linarith [prediction_pos ha]

theorem persistent_loss (ha : Admissible H) (hk : H.card = 2)
    (hf : ¬InfinitelyManyPrimeTuples H) :
    ∀ᶠ x in atTop, 1 / rootLog x <
      exceptionalMass H x (fifth x) (nearRoot x)
        (allowanceAt H (fifth x) (nearRoot x) (rootLog x) 1000) := by
  have hh : ¬∃ᶠ x in atTop, rareLosses H fifth 1000 x := fun hr => hf (pairs_of_rare ha hk hr)
  simpa only [not_frequently,rareLosses,not_le] using hh

def initialPower (H : Finset ℕ) := 1/(2*edge H)
def early (H : Finset ℕ) := powerCut (fun _ => initialPower H)

theorem early_estimates (ha : Admissible H) (hd : 0 < H.card) :
    0 < initialPower H ∧ initialPower H < 1/2 ∧ LogDepth (early H) (initialPower H) ∧
    ∀ᶠ x : ℕ in atTop, (1/2) * ((x+1:ℝ) * rho H (early H x)) ≤ roughCount H (early H x) x := by
  have hp := edge_gt hd
  have hp' := zero_lt_one.trans hp
  have hα : 0 < initialPower H := by unfold initialPower; positivity
  have hα' : initialPower H < 1/2 :=
    one_div_lt_one_div_of_lt (by norm_num) (by linarith : 2 < 2*edge H)
  have he : edge H * initialPower H = 1/2 := by rw [initialPower]; field_simp; ring
  have hz : LogDepth (early H) (initialPower H) := powerCut_depth tendsto_const_nhds hα
  have hb : (1:ℝ)/2 < 1 - ((edge H * initialPower H)^H.card)^4 := by
    rw [he]
    have h := pow_le_of_le_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1:ℝ)/2 ≤ 1) hd.ne'
    linarith [pow_le_pow_left₀ (by positivity) h 4]
  exact ⟨hα,hα',hz,fixed_pattern_lower ha hd hz hα (by rw [he]; norm_num) hb⟩

/-- The same reciprocal-mass target suffices in every positive dimension. -/
theorem tuples_of_rare (ha : Admissible H) (hd : 0 < H.card)
    (hr : ∃ᶠ x in atTop, rareLosses H (early H) (7 * lateFactor H * H.card) x) :
    InfinitelyManyPrimeTuples H := by
  have hp' := zero_lt_one.trans (edge_gt hd)
  have hK : 0 < lateFactor H := by unfold lateFactor; positivity
  obtain ⟨hα,hα',hz,hs⟩ := early_estimates ha hd
  refine infinitelyMany_of_rare ha hz hα hα' (by positivity) hK.le (by norm_num)
    (general_late_classes ha hd) hs ?_ hr
  have hm : prediction H ≤ mainTerm H (initialPower H) := by
    rw [← half_main,mainTerm,mainTerm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_left (exp_pos _).le hα hα'.le) _) (singularSeries_pos ha).le
  have ht := Nat.cast_pos (α := ℝ) |>.mpr hd
  have hv := prediction_pos ha
  linarith only [mul_le_mul_of_nonneg_left hm
    (show 0 ≤ lateFactor H * H.card by positivity),
    show 0 < lateFactor H * H.card * prediction H by positivity]

end
end TupleTransfer.Lower
