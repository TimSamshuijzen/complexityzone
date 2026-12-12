import BitstringSieve.MixedDivisors

/-!
The finite argument on the actual trials. W is the signed sieve weight
and V is a smaller root equal to one away from the small-prime set.
No hypothesis about the distribution of primes is used in the inequalities.
-/
open Finset Real Filter
open scoped Topology
namespace BitstringSieve.Mixed
noncomputable section

/-- Cauchy–Schwarz with the error of a smaller root on the small-factor set.
The first term measures the failure of product-model orthogonality on T. -/
theorem small_factor_bound {T U : Finset ℕ} (hU : U ⊆ T) (W V : ℕ → ℝ)
    (hv : ∀ i ∈ T \ U, V i = 1) :
    (∑ i ∈ U, W i)^2 ≤
      2 * (∑ i ∈ T, W i * (1 - V i))^2 +
      2 * (∑ i ∈ T, (W i)^2) * ((∑ i ∈ T, (V i)^2) - (T \ U).card) := by
  have he : (∑ i ∈ T, W i * (1 - V i)) =
      (∑ i ∈ U, W i) - (∑ i ∈ U, W i * V i) := by
    rw [← sum_sdiff hU]
    have hz : (∑ i ∈ T \ U, W i * (1 - V i)) = 0 :=
      sum_eq_zero fun i hi => by rw [hv i hi, sub_self, mul_zero]
    rw [hz, zero_add, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  have hn : (∑ i ∈ T, (V i)^2) - (T \ U).card = ∑ i ∈ U, (V i)^2 := by
    rw [← sum_sdiff hU]
    have he : (∑ i ∈ T \ U, (V i)^2) = ((T \ U).card : ℝ) := by
      calc
        _ = ∑ _i ∈ T \ U, (1 : ℝ) := sum_congr rfl fun i hi => by rw [hv i hi, one_pow]
        _ = _ := by simp
    rw [he, add_sub_cancel_left]
  have hw : (∑ i ∈ U, (W i)^2) ≤ ∑ i ∈ T, (W i)^2 :=
    sum_le_sum_of_subset_of_nonneg hU fun _ _ _ => sq_nonneg _
  have hc := (sum_mul_sq_le_sq_mul_sq U W V).trans
    (mul_le_mul_of_nonneg_right hw (sum_nonneg fun i _ => sq_nonneg (V i)))
  rw [he, hn]
  linarith only [hc, sq_nonneg ((∑ i ∈ U, W i) - 2 * (∑ i ∈ U, W i * V i))]

/-- Keep only trials whose partner is above the support of the larger root. -/
def retained (N h : ℕ) (α : ℝ) (D : ℕ) :=
  (trials N h α).filter fun a => D < partner h a

def smallFactors (N h : ℕ) (α : ℝ) (D y : ℕ) :=
  (retained N h α D).filter fun a => (partner h a).minFac ≤ y

def roughComposites (N h : ℕ) (α : ℝ) (D y : ℕ) :=
  ((retained N h α D) \ smallFactors N h α D y).filter fun a => ¬(partner h a).Prime

/-- Bound the number of lost prime partners without any prime-counting input. -/
theorem discarded_bound (N h : ℕ) (α : ℝ) (D : ℕ) :
    ((pairs N h α).filter fun a => partner h a ≤ D).card ≤ D := by
  refine le_trans (card_le_card_of_injOn (fun a => partner h a - 1) ?_ ?_) (card_range D).le
  · intro a ha
    obtain ⟨hp,hu⟩ := mem_filter.mp ha
    have := (mem_pairs.mp hp).2.two_le
    exact mem_range.mpr (show partner h a - 1 < D by omega)
  · intro a ha b hb he
    have h₁ := (mem_pairs.mp (mem_filter.mp ha).1).2.two_le
    have h₂ := (mem_pairs.mp (mem_filter.mp hb).1).2.two_le
    change partner h a - 1 = partner h b - 1 at he
    unfold partner at *
    omega

/-- Only the signed weight on rough composites remains after removing
small prime factors, up to the discarded initial prime partners. -/
theorem rough_balance (N h : ℕ) (α : ℝ) {D y : ℕ} (hy : y ≤ D) (W : ℕ → ℝ)
    (hw : ∀ a ∈ retained N h α D, (partner h a).Prime → W a = 1) :
    (∑ a ∈ retained N h α D, W a) -
      (∑ a ∈ smallFactors N h α D y, W a) -
      (∑ a ∈ roughComposites N h α D y, W a) =
      ((pairs N h α).card : ℝ) - ((pairs N h α).filter fun a => partner h a ≤ D).card := by
  let T := retained N h α D
  let U := smallFactors N h α D y
  let R := T \ U
  have hu : U ⊆ T := filter_subset _ _
  have hr : R.filter (fun a => (partner h a).Prime) =
      (pairs N h α).filter fun a => ¬ partner h a ≤ D := by
    ext a
    simp only [R, T, U, smallFactors, retained, mem_filter, mem_sdiff, mem_pairs]
    by_cases hp : (partner h a).Prime
    · have he := hp.minFac_eq
      simp only [hp, he]
      by_cases ht : D < partner h a
      · simp [ht, hy.trans_lt ht]
      · simp [ht, le_of_not_gt ht]
    · simp [hp]
  have he : (∑ a ∈ R.filter (fun a => (partner h a).Prime), W a) =
      ((pairs N h α).card : ℝ) - ((pairs N h α).filter fun a => partner h a ≤ D).card := by
    rw [sum_congr rfl (g := fun _ => (1:ℝ)) (fun a ha =>
      hw a (mem_sdiff.mp (mem_filter.mp ha).1).1 (mem_filter.mp ha).2), hr, sum_const,
      nsmul_eq_mul, mul_one, eq_sub_iff_add_eq, ← Nat.cast_add, add_comm,
      filter_card_add_filter_neg_card_eq_card]
  rw [← he, ← sum_sdiff hu, add_sub_cancel_right]
  exact sub_eq_of_eq_add (sum_filter_add_sum_filter_not R (fun a => (partner h a).Prime) W).symm

/-- An exact comparison with the original Möbius tail, with both
truncation levels free. In applications the right hand side is o(Z). -/
theorem tail_plus_rough (N h : ℕ) (α : ℝ) (K : ℕ) {D y : ℕ} (hy : y ≤ D) (W : ℕ → ℝ)
    (hw : ∀ a ∈ retained N h α D, (partner h a).Prime → W a = 1) :
    tailSum N h α K + (∑ a ∈ roughComposites N h α D y, W a) =
      ((∑ a ∈ retained N h α D, W a) - shortSum N h α K) -
        (∑ a ∈ smallFactors N h α D y, W a) + powerSum N h α +
        ((pairs N h α).filter fun a => partner h a ≤ D).card := by
  linarith only [rough_balance N h α hy W hw, mixed_identity N h α K]

/-- The limiting signed profile, evaluated at log d / log X. -/
def profile (t : ℝ) := 2 * max (1 - 9*t/2) 0 - max (1 - 8*t) 0

theorem profile_initial {t : ℝ} (ht : t ≤ 1/8) : profile t = 1-t := by
  rw [profile, max_eq_left (by linarith : 0 ≤ 1 - 9*t/2),
    max_eq_left (by linarith : 0 ≤ 1 - 8*t)]
  ring

theorem profile_end {t : ℝ} (ht : 2/9 ≤ t) : profile t = 0 := by
  rw [profile, max_eq_right (by linarith : 1 - 9*t/2 ≤ 0),
    max_eq_right (by linarith : 1 - 8*t ≤ 0)]
  ring

/-- No negative term comes from a semiprime with at most one factor
in the support. Here t is the normalized log of its smaller prime. -/
theorem semiprime_weight {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ 1 - profile t ∧ 1 - profile t ≤ 1 := by
  simp only [profile, max_def]
  split_ifs <;> constructor <;> linarith

/-- A pattern with two small factors can have negative weight. -/
theorem negative_example :
    1 - 2 * profile (1/10) + profile (2/10) = -(3/5) := by
  norm_num [profile, max_def]

end
end BitstringSieve.Mixed
