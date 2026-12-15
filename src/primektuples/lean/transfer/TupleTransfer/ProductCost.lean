import TupleTransfer.RestrictedCells

/-!
# Discarding forced products costs a vanishing fraction

The total loss is bounded by the number of ordered pairs of trials
times the number of offsets. At the two-fifths split this is at most
|H| x^(9/10), hence negligible even on the prime-tuple scale.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {H S I J : Finset ℕ} {x u v y i j n k : ℕ} {A M a b : ℝ}
variable {U V : ℕ → Finset ℕ}

theorem stage_trial (hi : i ∈ stages u v) : trial i ≤ v := by
  have hh := (mem_Ico.mp hi).2
  rcases Depth.cutoff_le v with h|h
  · exact (prm_strictMono.monotone hh).trans h
  omega

theorem product_size (x : ℕ) :
    (twoFifths x:ℝ) * x.sqrt ≤ (x:ℝ)^((9:ℝ)/10) := by
  have h : (twoFifths x:ℝ) ≤ (x:ℝ)^((2:ℝ)/5) := Nat.floor_le (by positivity)
  have he : (x.sqrt:ℝ) ≤ (x:ℝ)^((1:ℝ)/2) := by
    rw [← Real.sqrt_eq_rpow,← Real.nat_floor_real_sqrt_eq_nat_sqrt]
    exact Nat.floor_le (by positivity)
  refine (mul_le_mul h he (by positivity) (by positivity)).trans_eq ?_
  rw [← Real.rpow_add_of_nonneg (by positivity) (by norm_num) (by norm_num)]
  norm_num

theorem pair_modulus {r : ℕ} (hi : i ∈ stages (fifth x) (twoFifths x))
    (hj : j ∈ stages (fifth x) x.sqrt) (hr : r ∈ stages (fifth x) (twoFifths x)) :
    (trial i:ℝ) * trial j ≤ (x:ℝ)^((9:ℝ)/10) ∧
    (trial i:ℝ) * trial j * trial r ≤ (x:ℝ)^((13:ℝ)/10) := by
  have hh := (mul_le_mul (Nat.cast_le (α := ℝ) |>.mpr (stage_trial hi))
    (Nat.cast_le.mpr (stage_trial hj)) (by positivity) (by positivity)).trans (product_size x)
  have hl : (trial r:ℝ) ≤ (x:ℝ)^((2:ℝ)/5) :=
    (Nat.cast_le.mpr (stage_trial hr)).trans (Nat.floor_le (by positivity))
  refine ⟨hh,(mul_le_mul hh hl (by positivity) (by positivity)).trans_eq ?_⟩
  rw [← Real.rpow_add_of_nonneg (by positivity) (by norm_num) (by norm_num)]
  norm_num

theorem product_cost_zero (k : ℕ) :
    Tendsto (fun x : ℕ => (twoFifths x:ℝ) * x.sqrt * scale k x) atTop (𝓝 0) := by
  have ht := ((isLittleO_log_rpow_rpow_atTop (k:ℝ)
    (by norm_num : (0:ℝ) < 1/10)).tendsto_div_nhds_zero).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  refine squeeze_zero' (Eventually.of_forall fun x => mul_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (scale_nonneg k x)) ?_ ht
  filter_upwards [eventually_gt_atTop 0] with x hx
  refine (mul_le_mul_of_nonneg_right (product_size x) (scale_nonneg k x)).trans_eq ?_
  have hp : (0:ℝ) < x := by positivity
  simp only [Function.comp_apply,scale,Real.rpow_natCast]
  rw [← mul_div_assoc,div_eq_div_iff (by positivity) (by positivity),mul_right_comm,
    ← Real.rpow_add hp,show (9:ℝ)/10+1/10 = 1 by norm_num,Real.rpow_one,mul_comm]

theorem retained_slack (ha : Admissible H) (hk : H.card = 2) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ x in atTop, ∀ h, retainedGap H x (fifth x) (twoFifths x) x.sqrt h ≤
      conditionedGap H x (fifth x) (twoFifths x) x.sqrt + ε * roughCount H (fifth x) x := by
  have s := pair_start ha hk
  have ht := (product_cost_zero H.card).const_mul (H.card:ℝ)
  rw [mul_zero] at ht
  have hg := ((plus_one_density H s.depth s.ap).const_mul (3/25)).const_mul ε
  filter_upwards [ht.eventually_lt hg (mul_pos he (mul_pos s.dp (main_pos ha s.ap))),
    s.supply,(s.depth.grows s.ap).eventually (eventually_ge_atTop 2)] with x hx hh h₂
  have hu : H.card * ((twoFifths x:ℝ)*x.sqrt) < ε * (3/25 * expectedStarts H x (fifth x)) := by
    refine lt_of_mul_lt_mul_right ?_ (scale_nonneg H.card x)
    rw [mul_assoc,mul_assoc ε,mul_assoc (3/25:ℝ)]
    exact hx
  intro h
  unfold retainedGap
  linarith only [retained_cost H x h (twoFifths x) x.sqrt h₂,
    hu.trans_le (mul_le_mul_of_nonneg_left hh he.le)]

end
end TupleTransfer.Lower.Collision
