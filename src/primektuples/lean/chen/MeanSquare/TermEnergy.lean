import MeanSquare.Tail

/-! The Fourier energy budget of one omitted squarefree term. -/

open Finset Filter Real
noncomputable section
namespace TupleTransfer.MeanSquare

variable {p N : ℕ} {s : Finset ℕ} {L K : ℝ}

private lemma local_variance (hp : p.Prime) :
    (∑ i ∈ range p, localWeight p i ^ 2) / p = 1/((p:ℝ)-1) := by
  let a := 1/((p:ℝ)-1)
  have he (i) : localWeight p i ^ 2 = (a-1)*localWeight p i + a := by
    unfold localWeight a
    split <;> ring
  simp_rw [he,sum_add_distrib,← mul_sum,local_sum hp,sum_const,card_range,nsmul_eq_mul]
  have hn : (0:ℝ) < p := by exact_mod_cast hp.pos
  simp only [mul_zero,zero_add,mul_div_cancel_left₀ _ hn.ne']
  rfl

lemma term_variance (hs : Good s) :
    (∑ i ∈ range (D s), term s i ^ 2) / D s = main s 0 := by
  have ht : (0:ℝ) < D s := by exact_mod_cast hs.pos
  let F := fun p i => localWeight p i ^ 2
  have hf (p) (_ : p ∈ s) : Per p (F p) :=
    fun _ _ he => congrArg (· ^ 2) (local_per p he)
  simp only [term,← prod_pow]
  change (∑ i ∈ range (D s), ∏ p ∈ s, F p i) / D s = _
  rw [prod_mean hs hf (dvd_refl _),mul_div_cancel_left₀ _ ht.ne']
  refine prod_congr rfl fun p hp => ?_
  simpa only [F,u,localWeight,dvd_zero,if_true,neg_neg] using local_variance (hs p hp)

private lemma variance_product (hs : Good s) :
    (D s:ℝ)*main s 0 ^ 2 ≤ if 2 ∈ s then 2 else 1 := by
  induction s using Finset.induction_on with
  | empty => simp [D,main]
  | @insert p s hn ih =>
    have hp := hs p (mem_insert_self _ _)
    have ht := ih (hs.sub (subset_insert p s))
    rw [show D (insert p s) = p * D s from prod_insert hn,
      show main (insert p s) 0 = u p 0 * main s 0 from prod_insert hn,Nat.cast_mul,mul_pow,
      mul_mul_mul_comm]
    by_cases he : p = 2
    · subst p
      simp only [if_neg hn] at ht
      norm_num [u,localWeight]
      linarith
    have hu : p * u p 0 ^ 2 ≤ 1 := by
      have h : (3:ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p from by have := hp.two_le; omega)
      have hd : 0 < (p:ℝ)-1 := by linarith
      simp only [u,localWeight,dvd_zero,if_true,neg_neg]
      field_simp
      nlinarith
    simp only [mem_insert,Ne.symm he,false_or]
    exact (mul_le_of_le_one_left (by positivity) hu).trans ht

lemma term_energy (hs : Good s) (hL : 1 ≤ L) (hk : L ≤ K)
    (hN : K^132 ≤ N) (hd : radius L < D s) (hu : D s ≤ radius K) :
    energy N (term s) ≤ 4*((N:ℝ)/L^8) := by
  have hp := zero_lt_one.trans_le hL
  have hK := hL.trans hk
  have h1 : L^16 ≤ (D s:ℝ) := le_of_lt (Nat.lt_of_floor_lt hd)
  have h2 : (D s:ℝ) ≤ K^16 := (Nat.cast_le.mpr hu).trans (radius_le K)
  have h3 : (D s:ℝ) ≤ N/L^8 := by
    rw [le_div_iff₀ (by positivity)]
    exact (mul_le_mul h2 (pow_le_pow_left₀ hp.le hk 8) (by positivity) (by positivity)).trans
      ((le_of_eq (pow_add K 16 8).symm).trans ((pow_le_pow_right₀ hK (by decide)).trans hN))
  have hm : main s 0 ≤ 2/L^8 := by
    rw [le_div_iff₀ (by positivity)]
    apply le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow,← pow_mul,mul_comm]
    have hv := variance_product hs
    refine (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)).trans (hv.trans ?_)
    split <;> norm_num
  have hf : Per (D s) (fun n => term s n ^ 2) :=
    fun _ _ he => congrArg (· ^ 2) (term_per s he)
  have hb (n) : |term s n ^ 2| ≤ 1 := by
    rw [abs_pow]
    simpa using pow_le_pow_left₀ (abs_nonneg _) (hs.bound n) 2
  have he := (abs_le.mp (period_error hs.pos hf hb N)).2
  rw [term_variance hs] at he
  rw [energy,sum_one]
  simp only [div_eq_mul_inv] at hm h3 ⊢
  linarith only [he,h3,mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg N)]

end TupleTransfer.MeanSquare
