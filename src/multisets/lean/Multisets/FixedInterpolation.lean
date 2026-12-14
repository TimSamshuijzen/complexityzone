import Multisets.FixedWeights

/-!
# Exact interpolation and the minimum L² correction

The lowest active prime gives a triangular interpolation procedure.
Thus feasibility of the coefficient equations on the full rough set is
unconditional. For any specified cutoff and tolerance, the best possible
norm of the correction is attained. Its size is a separate issue.
-/

open Filter Topology Finset AddCircle
open scoped InnerProductSpace ComplexConjugate

namespace Multisets.PrimeFourier

variable {η x : ℝ}

private theorem coeff_exponential (d : ℂ) (k : ℤ) (m : ℕ) :
    coeff (d • (fourier k : Signal)) m = if (m:ℤ) = k then d else 0 := by
  have he := orthonormal_iff_ite.mp (orthonormal_fourier (T := 1)) (m:ℤ) k
  change ⟪asL2 (fourier (m:ℤ)),asL2 (fourier k)⟫_ℂ = _ at he
  rw [coeff,map_smul,inner_smul_right,he]
  split <;> simp

/-- Adding the frequency m-2p cannot change any earlier coefficient
when p is the first active prime. -/
private theorem pivot (p : ℕ) (hp : p ∈ active x η)
    (hmin : ∀ a ∈ active x η, p ≤ a) (m n : ℕ) (hn : n ≤ m) (d : ℂ) :
    coeff (shifts x η * (d • (fourier ((m:ℤ)-2*p) : Signal))) n =
      if n = m then (Real.log p:ℂ) * d else 0 := by
  have ht (a : ℕ) :
      tone (Real.log a) (2*a) * (d • (fourier ((m:ℤ)-2*p) : Signal)) =
        ((Real.log a:ℂ) * d) • (fourier (2*(a:ℤ)+((m:ℤ)-2*p)) : Signal) := by
    ext1 t
    simp only [tone,ContinuousMap.mul_apply,ContinuousMap.smul_apply,smul_eq_mul,
      Nat.cast_mul,Nat.cast_ofNat,fourier_add]
    ring
  rw [shifts_active,sum_mul,coeff_sum,sum_eq_single_of_mem p hp]
  · rw [ht,coeff_exponential]
    split_ifs <;> first | rfl | omega
  · intro a ha hne
    have := hmin a ha
    rw [ht,coeff_exponential,if_neg (by omega)]

theorem interpolate (hx : 0 < x) (h : (active x η).Nonempty)
    (S : Finset ℕ) (D : ℕ → ℂ) :
    ∃ V : Signal, ∀ m ∈ S, coeff (shifts x η * V) m = D m := by
  let p := (active x η).min' h
  have hp : p ∈ active x η := min'_mem _ _
  have hmin (a) (ha : a ∈ active x η) : p ≤ a := min'_le _ _ ha
  have pp := ((mem_primesTo hx.le).mp (mem_filter.mp hp).1).1
  have hl : (Real.log p : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.log_pos (by exact_mod_cast pp.one_lt)).ne'
  induction S using Finset.induction_on_max with
  | h0 => exact ⟨0,by simp⟩
  | step m S hlt ih =>
    obtain ⟨F,hF⟩ := ih
    let d := (D m - coeff (shifts x η * F) m) / (Real.log p : ℂ)
    refine ⟨F + d • (fourier ((m:ℤ)-2*p) : Signal),?_⟩
    intro n hn
    have hle : n ≤ m := (mem_insert.mp hn).elim (fun h => h.le) (fun h => (hlt n h).le)
    rw [mul_add,show ∀ A B : Signal, coeff (A+B) n = coeff A n + coeff B n from
      fun A B => by rw [coeff,coeff,coeff,map_add,inner_add_right],
      pivot p hp hmin m n hle d]
    rcases mem_insert.mp hn with rfl | hn
    · rw [if_pos rfl]
      unfold d
      rw [mul_div_cancel₀ _ hl,add_sub_cancel]
    · rw [if_neg (hlt n hn).ne,add_zero,hF n hn]

theorem active_eventually (hη : 0 < η) (hη' : η < 1/2) :
    ∀ᶠ x in atTop, (active x η).Nonempty := by
  filter_upwards [(active_mass hη hη').eventually_const_lt (by positivity : 0 < η/4)]
    with x h
  apply nonempty_iff_ne_empty.mpr
  intro he
  simp [he] at h

/-- The nontrivial cutoff and exact main term on the full rough set.
This theorem does not impose a norm bound on the model. -/
theorem fixedCutoff_interpolate (hη : 0 < η) (hη' : η < 1/2) :
    ∀ᶠ x in atTop, ∃ V : Signal,
      ‖shifts x η - fixedCutoff x η * shifts x η‖ ≤ x / Real.log x ^ 4 ∧
      ∀ m ∈ roughInterior x η, coeff (shifts x η * V) m = prediction hη hη' x m := by
  filter_upwards [active_eventually hη hη',eventually_gt_atTop 1] with x ha hx
  obtain ⟨V,hV⟩ := interpolate (by linarith : 0 < x) ha (roughInterior x η) (prediction hη hη' x)
  exact ⟨V,fixedCutoff_error hx η,hV⟩

/-- The worst normalized discrepancy over the test polynomials.
Zero denominators contribute zero. The interpolation theorem ensures
that their corresponding unnormalized constraints are satisfied. -/
noncomputable def correctionCost (A F : Signal) (S : Finset ℕ) (D : ℕ → ℂ) (T : ℝ) :=
  ⨆ c : S → ℂ, (‖∑ i : S, conj (c i) * (coeff (A*F) i.val - D i.val)‖ -
    T * ∑ i : S, ‖c i‖) / ‖asL2 (star A * poly S c)‖

theorem correctionCost_le {A F V : Signal} {S : Finset ℕ} {D : ℕ → ℂ} {T : ℝ}
    (hm : ∀ m ∈ S, ‖coeff (A*V) m - D m‖ ≤ T) :
    correctionCost A F S D T ≤ ‖asL2 (F-V)‖ := by
  apply ciSup_le
  intro c
  by_cases hz : ‖asL2 (star A * poly S c)‖ = 0
  · rw [hz,div_zero]; exact norm_nonneg _
  rw [div_le_iff₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)),sub_le_iff_le_add]
  exact discrepancy_of_model le_rfl hm c

/-- An optimal continuous model exists. Its correction belongs to
the finite span of the translated shifts and attains the dual value. -/
theorem optimal_model (hx : 0 < x) (h : (active x η).Nonempty)
    (F : Signal) (S : Finset ℕ) (D : ℕ → ℂ) {T : ℝ} (ht : 0 ≤ T) :
    ∃ V : Signal, (∀ m ∈ S, ‖coeff (shifts x η * V) m - D m‖ ≤ T) ∧
      ‖asL2 (F-V)‖ = correctionCost (shifts x η) F S D T := by
  let A := shifts x η
  obtain ⟨G,hG⟩ := interpolate hx h S D
  have he : DiscrepancyBound A F S D ‖asL2 (F-G)‖ T :=
    discrepancy_of_model le_rfl (fun m hm => by
      rw [show A = shifts x η from rfl,hG m hm,sub_self,norm_zero]
      exact ht)
  let r (c : S → ℂ) := (‖∑ i : S, conj (c i) * (coeff (A*F) i.val - D i.val)‖ -
    T * ∑ i : S, ‖c i‖) / ‖asL2 (star A * poly S c)‖
  have hb : BddAbove (Set.range r) := by
    refine ⟨‖asL2 (F-G)‖,?_⟩
    rintro _ ⟨c,rfl⟩
    unfold r
    by_cases hz : ‖asL2 (star A * poly S c)‖ = 0
    · rw [hz,div_zero]; exact norm_nonneg _
    rw [div_le_iff₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)),sub_le_iff_le_add]
    exact he c
  let R := correctionCost A F S D T
  have hle (c) : r c ≤ R := le_ciSup hb c
  have hr : 0 ≤ R := by
    have hz : r 0 = 0 := by simp [r]
    exact hz ▸ hle 0
  have hd : DiscrepancyBound A F S D R T := by
    intro c
    rcases (norm_nonneg (asL2 (star A * poly S c))).eq_or_lt with hz | hp
    · have h' := he c
      rw [← hz,mul_zero] at h' ⊢
      exact h'
    exact sub_le_iff_le_add.mp ((div_le_iff₀ hp).mp (hle c))
  obtain ⟨c,hc,hm⟩ := model_of_discrepancy hr ht hd
  refine ⟨F - star A * poly S c,hm,le_antisymm ?_ (correctionCost_le hm)⟩
  rw [sub_sub_cancel]
  exact hc

/-- A single explicit model cost remains for the amplitude cutoff.
The optimality statement does not estimate it from above. -/
theorem best_fixedCutoff (hη : 0 < η) (hη' : η < 1/2) :
    ∀ᶠ x in atTop,
      let A := shifts x η
      let F := fixedCutoff x η * products (primeBump hη hη') x
      let S := roughInterior x η
      let D := prediction hη hη' x
      let T := x / Real.log x ^ 3
      ∃ V : Signal, ‖A - fixedCutoff x η * A‖ ≤ x / Real.log x ^ 4 ∧
        ‖asL2 (F-V)‖ = correctionCost A F S D T ∧
        ∀ m ∈ S, ‖coeff (A * V) m - D m‖ ≤ T := by
  filter_upwards [active_eventually hη hη',eventually_gt_atTop 1] with x ha hx
  have hx0 : 0 < x := by linarith
  have hl := Real.log_pos hx
  intro A F S D T
  obtain ⟨V,hm,he⟩ := optimal_model hx0 ha F S D (show 0 ≤ T by unfold T; positivity)
  exact ⟨V,fixedCutoff_error hx η,he,hm⟩

end Multisets.PrimeFourier
