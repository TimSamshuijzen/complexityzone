import TupleTransfer.GapUpper

/-!
# The gap correction has bounded second moment

Inserting a new prime p changes the square only at multiples of p.
Removing p from such a multiple preserves all the earlier local factors.
The resulting average costs converge by a telescoping majorant.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.ShortGaps
noncomputable section

variable {S : Finset ℕ} {p H : ℕ}

private theorem remove_prime (hp : p.Prime) (hn : p ∉ S) (hs : ∀ q ∈ S, q.Prime)
    (h : ℕ) : correction S (p*h) = correction S h := by
  refine prod_congr rfl fun q hq => ?_
  have hnd : ¬ q ∣ p := by
    intro hd
    exact hn (((Nat.prime_dvd_prime_iff_eq (hs q hq) hp).mp hd) ▸ hq)
  simp only [(hs q hq).dvd_mul,hnd,false_or]

private theorem multiples (hp : p.Prime) (hn : p ∉ S) (hs : ∀ q ∈ S, q.Prime) (H : ℕ) :
    ∑ h ∈ (Icc 1 H).filter (p ∣ ·), correction S h ^ 2 =
      ∑ j ∈ Icc 1 (H/p), correction S j ^ 2 := by
  have he : (Icc 1 H).filter (p ∣ ·) = (Icc 1 (H/p)).image (p * ·) := by
    ext h
    constructor
    · intro hmem
      obtain ⟨hl,hd⟩ := mem_filter.mp hmem
      obtain ⟨j,rfl⟩ := hd
      obtain ⟨hpos,hmax⟩ := mem_Icc.mp hl
      refine mem_image.mpr ⟨j,mem_Icc.mpr ⟨?_,?_⟩,rfl⟩
      · exact Nat.pos_of_ne_zero (by rintro rfl; simp at hpos)
      · exact (Nat.le_div_iff_mul_le hp.pos).mpr (by rwa [mul_comm])
    · intro hmem
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hmem
      obtain ⟨hpos,hmax⟩ := mem_Icc.mp hj
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hp.pos hpos,
        by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hp.pos).mp hmax⟩,dvd_mul_right _ _⟩
  rw [he,sum_image (fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hp.pos he)]
  exact sum_congr rfl fun j _ => by rw [remove_prime hp hn hs]

private def cost (p : ℕ) := (bump p ^ 2 - 1) / p

private theorem cost_bounds (hp : 2 < p) :
    0 ≤ cost p ∧ cost p ≤ 2/((p:ℝ)-2) - 2/((p:ℝ)-1) := by
  have h : (3:ℝ) ≤ p := by exact_mod_cast hp
  have h₀ : (0:ℝ) < p := by linarith
  have h₁ : (0:ℝ) < p-1 := by linarith
  have h₂ : (0:ℝ) < p-2 := by linarith
  have hb : 1 ≤ bump p ^ 2 := one_le_pow₀ (bump_ge hp)
  refine ⟨div_nonneg (sub_nonneg.mpr hb) h₀.le,?_⟩
  unfold cost bump
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_nonneg (sub_nonneg.mpr h) h₂.le]

private theorem mean_product (S : Finset ℕ) (hs : ∀ p ∈ S, p.Prime ∧ 2 < p) (H : ℕ) :
    ∑ h ∈ Icc 1 H, correction S h ^ 2 ≤ H * exp (∑ p ∈ S, cost p) := by
  induction S using Finset.induction_on generalizing H with
  | empty => simp [correction,Nat.card_Icc]
  | @insert p S hn ih =>
    obtain ⟨hp,hp'⟩ := hs p (mem_insert_self _ _)
    have hs' : ∀ q ∈ S, q.Prime ∧ 2 < q := fun q hq => hs q (mem_insert_of_mem hq)
    let A := exp (∑ q ∈ S, cost q)
    let u := bump p ^ 2 - 1
    have hu : 0 ≤ u := sub_nonneg.mpr (one_le_pow₀ (bump_ge hp'))
    have ha : 0 ≤ A := (exp_pos _).le
    have he (h : ℕ) : correction (insert p S) h ^ 2 =
        correction S h ^ 2 + (if p ∣ h then u * correction S h ^ 2 else 0) := by
      rw [correction,prod_insert hn]
      unfold u correction
      split_ifs <;> ring
    simp_rw [he]
    rw [sum_add_distrib,← sum_filter,← mul_sum,
      multiples hp hn (fun q hq => (hs' q hq).1),sum_insert hn,exp_add]
    refine (add_le_add (ih hs' H) (mul_le_mul_of_nonneg_left ((ih hs' (H/p)).trans
      (mul_le_mul_of_nonneg_right Nat.cast_div_le ha)) hu)).trans ?_
    have hl := mul_le_mul_of_nonneg_right (add_one_le_exp (cost p))
      (show 0 ≤ (H:ℝ)*A by positivity)
    change (H:ℝ)*A + u*(H/p*A) ≤ H*(exp (cost p)*A)
    rw [show cost p = u/p from rfl] at hl ⊢
    simp only [div_eq_mul_inv] at hl ⊢
    linarith only [hl]

private theorem sum_cost (H : ℕ) : ∑ p ∈ oddPrimes H, cost p ≤ 2 := by
  let f := fun p : ℕ => -(2/((p:ℝ)-2))
  have he (p : ℕ) (hp : 2 < p) : cost p ≤ f (p+1)-f p := by
    have h := (cost_bounds hp).2
    unfold f
    rw [Nat.cast_add,Nat.cast_one,show (p:ℝ)+1-2 = p-1 by ring]
    linarith
  let M := max 3 (H+1)
  have hs : oddPrimes H ⊆ Ico 3 M := fun p hp =>
    mem_Ico.mpr ⟨(mem_odd.mp hp).2.2,(Nat.lt_succ_of_le (mem_odd.mp hp).1).trans_le
      (le_max_right _ _)⟩
  refine (sum_le_sum (fun p hp => he p (mem_odd.mp hp).2.2)).trans ?_
  refine (sum_le_sum_of_subset_of_nonneg hs (fun p hp _ =>
    (cost_bounds (mem_Ico.mp hp).1).1.trans (he p (mem_Ico.mp hp).1))).trans ?_
  rw [sum_Ico_sub f (le_max_left _ _)]
  have hm : (3:ℝ) ≤ M := by exact_mod_cast (show 3 ≤ M from le_max_left _ _)
  have h0 := div_nonneg (by norm_num : (0:ℝ) ≤ 2) (by linarith : 0 ≤ (M:ℝ)-2)
  unfold f
  norm_num
  simpa [M] using h0

/-- Uniform in the length. The sum even includes the positive odd indices. -/
theorem factor_second (H : ℕ) :
    ∑ h ∈ Icc 1 H, factor h ^ 2 ≤ H * exp 2 := by
  have he (h : ℕ) (hh : h ∈ Icc 1 H) : factor h ^ 2 = correction (oddPrimes H) h ^ 2 := by
    rw [correction_eq (mem_Icc.mp hh).1 (mem_Icc.mp hh).2]
  rw [sum_congr rfl he]
  exact (mean_product _ (fun p hp => (mem_odd.mp hp).2) H).trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (sum_cost H)) (Nat.cast_nonneg _))

end
end TupleTransfer.ShortGaps
