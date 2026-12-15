import TupleTransfer.OuterRows

/-!
# Same-member incidences in the large-product region are negligible

Split rows at sqrt(x) exp(-sqrt(log x)). Before this split use the
number of products. Above it use the initial sieve in one residue
and the vanishing sum of the remaining trial frequencies.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {H S I J : Finset ℕ} {x u v w y i j k n m h p q Q : ℕ} {a b d α β : ℝ}
variable {U : ℕ → Finset ℕ}

theorem same_split {K : ℝ} (s : Segment H x u y K)
    (hu : 2 ≤ u) (hv : u ≤ v) (hy : v ≤ y) :
    sameMass H x u y ≤
      (H.card:ℝ) * ((v:ℝ)*y) + Depth.upperFactor H * expectedStarts H x u *
        (log (rho H v) - log (rho H y)) := by
  obtain ⟨he,hd⟩ := stage_union hv hy
  rw [sameMass,he,sum_union hd]
  refine add_le_add ?_ ?_
  · refine (sum_le_sum (s := stages u v) fun i _ => same_row_count hu H x y i).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (stages_card u v)) (by positivity)).trans_eq
      (by ring)
  · have hh (i : ℕ) (hi : i ∈ stages v y) : i ∈ stages u y := he.symm ▸ mem_union_right _ hi
    have hp := (zero_le_one.trans (Depth.upperFactor_ge H))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (s.restrict hv hy).2.total_freq
      (mul_nonneg hp s.initial.le))
    rw [mul_sum]
    exact sum_le_sum fun i hi => same_row_bound s hu (hh i hi)

theorem near_product_size (hx : 1 < x) :
    (nearRoot x:ℝ) * x.sqrt ≤ (x:ℝ) * exp (-rootLog x) := by
  have hp := (show (1:ℝ) < x by exact_mod_cast hx)
  have hl := log_pos hp
  have hr : 0 < rootLog x := Real.sqrt_pos.mpr hl
  have hv : (nearRoot x:ℝ) ≤ (x:ℝ)^(nearExponent x) := Nat.floor_le (by positivity)
  have hy : (x.sqrt:ℝ) ≤ (x:ℝ)^((1:ℝ)/2) := by
    rw [← Real.sqrt_eq_rpow,← Real.nat_floor_real_sqrt_eq_nat_sqrt]
    exact Nat.floor_le (by positivity)
  refine (mul_le_mul hv hy (by positivity) (by positivity)).trans_eq ?_
  rw [← Real.rpow_add (by positivity),Real.rpow_def_of_pos (by positivity)]
  have he : log x * (nearExponent x + 1/2) = log x + -rootLog x := by
    have hh : rootLog x ^ 2 = log x := Real.sq_sqrt hl.le
    rw [nearExponent,← hh]
    field_simp
    ring
  rw [he,Real.exp_add,Real.exp_log (by positivity)]

theorem near_product_zero (k : ℕ) :
    Tendsto (fun x : ℕ => (nearRoot x:ℝ) * x.sqrt * scale k x) atTop (𝓝 0) := by
  have ht := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (2*k)).comp rootLog_grows
  refine squeeze_zero' (Eventually.of_forall fun x =>
    mul_nonneg (by positivity) (scale_nonneg k x)) ?_ ht
  filter_upwards [eventually_gt_atTop 1] with x hx
  refine (mul_le_mul_of_nonneg_right (near_product_size hx) (scale_nonneg k x)).trans_eq ?_
  have hp : (0:ℝ) < x := by positivity
  simp only [Function.comp_apply,pow_mul,scale,rootLog,Real.sq_sqrt (Real.log_natCast_nonneg x)]
  field_simp
  ring

theorem same_negligible (ha : Admissible H) (hk : H.card = 2) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ x in atTop, sameMass H x (fifth x) x.sqrt ≤ ε * roughCount H (fifth x) x := by
  have s := pair_start ha hk
  have ht := (near_product_zero H.card).const_mul (H.card:ℝ)
  rw [mul_zero] at ht
  have hg := ((plus_one_density H s.depth s.ap).const_mul (3/25)).const_mul (ε/2)
  have hb := ht.eventually_lt hg (mul_pos (half_pos he) (mul_pos s.dp (main_pos ha s.ap)))
  have hl := ((cost_limit s sqrt_depth).sub (cost_limit s nearRoot_depth)).const_mul
    (Depth.upperFactor H)
  simp only [sub_self,mul_zero,sub_sub_sub_cancel_left] at hl
  filter_upwards [segments_to s sqrt_depth (Eventually.of_forall fun _ => le_rfl),
    s.supply,(s.depth.grows s.ap).eventually (eventually_ge_atTop 2),hb,
    before_near fifth_depth (by norm_num) (by norm_num),nearRoot_le,
    hl.eventually_le_const (by positivity : 0 < ε/2 * (3/25))] with x seg hs hu h₁ hv hy h₂
  have ha' : H.card * ((nearRoot x:ℝ)*x.sqrt) < ε/2 * (3/25 * expectedStarts H x (fifth x)) := by
    refine lt_of_mul_lt_mul_right ?_ (scale_nonneg H.card x)
    rw [mul_assoc,mul_assoc (ε/2),mul_assoc (3/25:ℝ)]
    exact h₁
  refine (same_split seg hu hv hy).trans ?_
  linarith only [ha',mul_le_mul_of_nonneg_right h₂ seg.initial.le,
    mul_le_mul_of_nonneg_left hs he.le]

end
end TupleTransfer.Lower.Collision
