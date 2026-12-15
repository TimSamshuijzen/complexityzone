import TupleTransfer.ModelLimit

/-!
# A sharp exponent for the scalar estimates

For A = 2^j take a target exp(-c A/(j+1)^p). For p ≤ 1 this
would suffice for a positive lower density on the tuple scale.
For p > 1 a path using the same frequencies can still end at zero.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower

noncomputable section

variable {H : Finset ℕ} {x u y i : ℕ} {K d A B b : ℝ}
variable {a q : ℕ → ℝ} {N T : ℕ} {c α : ℝ} {z : ℕ → ℕ}

variable {p : ℝ}

def dyadicDepth (c p : ℝ) (j : ℕ) := c * (dyadic j / ((j:ℝ)+1)^p)

theorem depth_nn (hc : 0 < c) (p : ℝ) (j : ℕ) : 0 ≤ dyadicDepth c p j := by
  have := dyadic_grid.pos j
  unfold dyadicDepth
  positivity

theorem depth_summable_iff (hc : 0 < c) (p : ℝ) :
    Summable (fun j => dyadicDepth c p j / dyadic j) ↔ 1 < p := by
  rw [← Real.summable_one_div_nat_rpow,← summable_nat_add_iff 1 (G := ℝ)
    (f := fun n : ℕ => 1 / (n:ℝ)^p)]
  have he (j : ℕ) : dyadicDepth c p j / dyadic j = c * (1 / (↑(j+1:ℕ):ℝ)^p) := by
    have := dyadic_grid.pos j
    rw [dyadicDepth,Nat.cast_succ]
    field_simp
    ring
  simp only [he]
  refine ⟨?_,fun h => h.mul_left c⟩
  intro h
  simpa only [← mul_assoc,inv_mul_cancel₀ hc.ne',one_mul] using h.mul_left c⁻¹

theorem Start.positive_iff_dyadic (s : Start H z α K d) (hc : 0 < c) (hp : p ≤ 1) :
    PositiveLiminf H ↔ SeriesSaving H z (dyadicDepth c p) :=
  s.positive_iff_series (depth_nn hc p) (mt (depth_summable_iff hc p).mp (not_lt.mpr hp))

theorem Start.model_iff (s : Start H z α K d) (hd : d ≤ 1) (hl : 2*d < logCost H α)
    (hc : 0 < c) (p : ℝ) : Model.Extinction H z d (dyadicDepth c p) ↔ 1 < p :=
  (Model.extinction_iff s hd hl (depth_nn hc p)).trans (depth_summable_iff hc p)

theorem log_cost_large (ha : Admissible H)
    (h : 4 * prediction H < mainTerm H α) : 1 < logCost H α := by
  have hh := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
  have he : (1:ℝ) ≤ log 4 := by
    rw [show (4:ℝ) = 2^2 by norm_num,log_pow,Nat.cast_ofNat]
    norm_num at hh
    linarith
  exact he.trans_lt (log_lt_log (by norm_num : (0:ℝ) < 4)
    ((lt_div_iff₀ (prediction_pos ha)).mpr h))

theorem pairs_model_iff (ha : Admissible H) (hk : H.card = 2) (hc : 0 < c) (p : ℝ) :
    Model.Extinction H fifth (3/25) (dyadicDepth c p) ↔ 1 < p := by
  have hh := pair_gap ha hk
  rw [hk,Nat.cast_ofNat] at hh
  have hl := log_cost_large ha (by linarith only [hh] :
    4 * prediction H < mainTerm H (1/5))
  exact (pair_start ha hk).model_iff (by norm_num) (by linarith) hc p

theorem tuples_model_iff (ha : Admissible H) (hd : 0 < H.card) (hc : 0 < c) (p : ℝ) :
    Model.Extinction H (early H) (1/2) (dyadicDepth c p) ↔ 1 < p := by
  have he : mainTerm H (initialPower H) = edge H ^ H.card * prediction H := by
    rw [← half_main,mainTerm,mainTerm,mul_left_comm,← mul_pow,initialPower]
    congr 2
    have := zero_lt_one.trans (edge_gt hd)
    field_simp
    ring
  have hp : 4 < edge H ^ H.card := by
    refine lt_of_lt_of_le ?_ (le_self_pow₀ (edge_gt hd).le hd.ne')
    unfold edge
    linarith [show (1:ℝ) ≤ H.card by exact_mod_cast hd]
  have hl := log_cost_large ha ((mul_lt_mul_of_pos_right hp (prediction_pos ha)).trans_eq he.symm)
  exact (general_start ha hd).model_iff (by norm_num) (by linarith) hc p

theorem pairs_weighted_iff (ha : Admissible H) (hk : H.card = 2) (hc : 0 < c) :
    PositiveLiminf H ↔ SeriesSaving H fifth (dyadicDepth c 1) :=
  (pair_start ha hk).positive_iff_dyadic hc le_rfl

theorem tuples_weighted_iff (ha : Admissible H) (hd : 0 < H.card) (hc : 0 < c) :
    PositiveLiminf H ↔ SeriesSaving H (early H) (dyadicDepth c 1) :=
  (general_start ha hd).positive_iff_dyadic hc le_rfl

theorem twins_of_weighted (hc : 0 < c)
    (h : ∀ᶠ j : ℕ in atTop, ∀ᶠ x in atTop,
      tailRatio {0,2} x (fifth x) (nearRoot x) (2^j) ≤ exp (-(c * (2^j / ((j:ℝ)+1))))) :
    InfinitelyManyPrimeTuples {0,2} := by
  apply ((pairs_weighted_iff twins_admissible (by decide) hc).mpr _).infinite
  simpa only [SeriesSaving,dyadicDepth,dyadic,rpow_one] using h

end
end TupleTransfer.Lower
