import TupleTransfer.SparseTails

/-!
# The dyadic series test for arbitrary log savings

If the target weighted ratios are exp(-q j), the relevant series is
∑ q j / 2^j. Nonnegative q need not be monotone or tend to infinity.
An additive constant in the log saving costs only a geometric tail.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower

noncomputable section

variable {H : Finset ℕ} {x u y i : ℕ} {K d A B b : ℝ}
variable {a q : ℕ → ℝ} {N T : ℕ} {c α : ℝ} {z : ℕ → ℕ}

theorem dyadic_grows : Tendsto dyadic atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)

def offsetCost (K d : ℝ) := 1 + log (2*K)/2 - log d

def netDepth (K d : ℝ) (q : ℕ → ℝ) (j : ℕ) := q j / 2 - offsetCost K d

theorem exp_payment (hk : 0 < K) (hd : 0 < d) (q : ℕ → ℝ) (j : ℕ) :
    2 * K * exp (-q j) = payDepth d (netDepth K d q j) ^ 2 := by
  apply Real.log_injOn_pos (show 0 < 2 * K * exp (-q j) by positivity)
    (show 0 < payDepth d (netDepth K d q j) ^ 2 from sq_pos_of_pos (payDepth_pos hd _))
  rw [log_mul (by positivity) (exp_pos _).ne',log_exp,log_pow, payDepth,
    log_mul hd.ne' (exp_pos _).ne',log_exp,Nat.cast_ofNat,netDepth,offsetCost]
  ring

theorem net_credit (K d : ℝ) (q : ℕ → ℝ) (hnt : N ≤ T) :
    credit dyadic (netDepth K d q) N T =
      (∑ j ∈ Ico N T, q j / dyadic j) / 4 -
      offsetCost K d * (1 / dyadic N - 1 / dyadic T) := by
  have he (j : ℕ) (_ : j ∈ Ico N T) :
      gapWeight dyadic j * netDepth K d q j =
        q j / dyadic j / 4 - offsetCost K d * gapWeight dyadic j := by
    have hp := dyadic_grid.pos j
    rw [dyadic_weight,netDepth]
    field_simp
    ring
  rw [credit,sum_congr rfl he,sum_sub_distrib,← sum_div,← mul_sum,
    show ∑ j ∈ Ico N T, gapWeight dyadic j = _ from
      Depth.telescope (fun j => 1 / dyadic j) hnt]

theorem net_divergence (K d L : ℝ) (hq : ∀ j, 0 ≤ q j)
    (hs : ¬ Summable (fun j => q j / dyadic j)) (N : ℕ) :
    ∃ T ≥ N, L < credit dyadic (netDepth K d q) N T := by
  have hd := (not_summable_iff_tendsto_nat_atTop_of_nonneg
    (fun j => div_nonneg (hq j) (dyadic_grid.pos j).le)).mp hs
  obtain ⟨T,ht,hh⟩ := ((eventually_ge_atTop N).and (hd.eventually_gt_atTop
    ((∑ j ∈ range N, q j / dyadic j) +
      4 * (L + |offsetCost K d| * (1 / dyadic N))))).exists
  refine ⟨T,ht,?_⟩
  rw [net_credit K d q ht]
  rw [← sum_range_add_sum_Ico _ ht] at hh
  have hp : dyadic N ≤ dyadic T := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) ht
  have he := sub_nonneg.mpr (one_div_le_one_div_of_le (dyadic_grid.pos N) hp)
  have hg := mul_le_mul (le_abs_self (offsetCost K d))
    (sub_le_self (1 / dyadic N) (one_div_nonneg.mpr (dyadic_grid.pos T).le)) he (abs_nonneg _)
  linarith only [hh,hg]

def SeriesSaving (H : Finset ℕ) (z : ℕ → ℕ) (q : ℕ → ℝ) : Prop :=
  ∀ᶠ j in atTop, ∀ᶠ x in atTop, tailRatio H x (z x) (nearRoot x) (dyadic j) ≤ exp (-q j)

theorem Start.positive_iff_series (s : Start H z α K d) (hq : ∀ j, 0 ≤ q j)
    (hs : ¬ Summable (fun j => q j / dyadic j)) :
    PositiveLiminf H ↔ SeriesSaving H z q := by
  constructor
  · intro h
    obtain ⟨A,_,he⟩ := s.weighted_zero h
    filter_upwards [dyadic_grows.eventually_ge_atTop A] with j hj
    filter_upwards [he] with x hx
    rw [hx _ hj]
    exact (exp_pos _).le
  intro h
  apply s.weighted_series dyadic_grid (net_divergence K d (logCost H α) hq hs)
  filter_upwards [h] with j hj
  filter_upwards [hj] with x hx
  exact (mul_le_mul_of_nonneg_left hx (mul_nonneg (by norm_num) s.kp.le)).trans_eq
    (exp_payment s.kp s.dp q j)

end
end TupleTransfer.Lower
