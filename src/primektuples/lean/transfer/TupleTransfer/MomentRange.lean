import TupleTransfer.MomentLimit

/-!
# Where the frequency products lie in moment space

Every pair of distinct trials leaves total frequency between one
and two. The lower bound needs a reverse estimate for the log loss.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {H : Finset ℕ} {x u y i n m h g p q : ℕ} {K B : ℝ}
variable {d α γ c : ℝ} {z Y : ℕ → ℕ} {b t : ℕ → ℝ}
variable {w a l : ℕ} {E T δ : ℝ}

theorem pair_frequency_range (ha : Admissible H) (hk : H.card = 2) :
    ∀ᶠ x : ℕ in atTop, let L := ∑ i ∈ stages (fifth x) x.sqrt, freq H i
      3/2 ≤ L ∧ L ≤ 11/6 ∧ ∀ i ∈ stages (fifth x) x.sqrt, freq H i ≤ 1/1000 := by
  have s := pair_start ha hk
  have hl : 3/2 < logCost H (1/5) := by
    have he : mainTerm H (1/5) = (25/4) * prediction H := by
      rw [← half_main,mainTerm,mainTerm,hk]
      ring
    rw [logCost,he,mul_div_cancel_right₀ _ (prediction_pos ha).ne',
      show (25:ℝ)/4 = (2 * (5/4))^2 by norm_num,log_pow,log_mul (by norm_num) (by norm_num)]
    push_cast
    linarith [log_two_gt_d9,one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 5/4)]
  have ht := freq_tendsto s sqrt_depth (Eventually.of_forall fun _ => le_rfl)
  filter_upwards [segments_to s sqrt_depth (Eventually.of_forall fun _ => le_rfl),
    ht.eventually_const_le hl,ht.eventually_le_const (pair_cost_sharp ha hk),
    s.mesh_zero.eventually_le_const (by norm_num : (0:ℝ) < 1/1000)] with x seg h₁ h₂ hm
  exact ⟨h₁,h₂,fun _ hi => (seg.freq_le hi).trans hm⟩

variable {J : Finset ℕ} {f : ℕ → ℝ}

theorem triple_range (hf : ∀ i, 0 ≤ f i) (h₁ : 3/2 ≤ ∑ i ∈ J, f i)
    (h₂ : (∑ i ∈ J, f i) ≤ 11/6) (hm : ∀ i ∈ J, f i ≤ 1/1000) :
    distinctMass f 2 J ≤ distinctMass f 3 J ∧ distinctMass f 3 J ≤ 2 * distinctMass f 2 J := by
  have hr (i : ℕ) (hi : i ∈ J) (j : ℕ) (hj : j ∈ J.erase i) :
      1 ≤ distinctMass f 1 ((J.erase i).erase j) ∧
        distinctMass f 1 ((J.erase i).erase j) ≤ 2 := by
    rw [distinct_one]
    have he := sum_erase_add _ f hi
    have he' := sum_erase_add _ f hj
    have h := mem_of_mem_erase hj
    constructor <;> linarith only [he,he',h₁,h₂,hm _ hi,hm _ h,hf i,hf j]
  have expand (A : Finset ℕ) (r : ℕ) : distinctMass f (r+1) A =
      ∑ i ∈ A, f i * distinctMass f r (A.erase i) := by rw [distinctMass]
  rw [expand J 1,expand J 2]
  simp only [expand _ 1,distinct_one]
  constructor
  · refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (sum_le_sum fun j hj => ?_) (hf i)
    exact le_mul_of_one_le_right (hf j) (by rw [← distinct_one]; exact (hr i hi j hj).1)
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [mul_left_comm (2:ℝ),mul_sum _ _ (2:ℝ)]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun j hj => ?_) (hf i)
  rw [mul_comm (2:ℝ),← distinct_one]
  exact mul_le_mul_of_nonneg_left (hr i hi j hj).2 (hf j)

end
end TupleTransfer.Lower.Collision
