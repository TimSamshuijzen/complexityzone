import MeanSquare.Model

/-! A common main term for the tests of period q ≤ R. -/

open Finset Filter Real
noncomputable section
namespace TupleTransfer.MeanSquare

def rate (q a : ℕ) := (∏ p ∈ q.primeFactors, (1 + localWeight p a)) / (q:ℝ)
def expected (q : ℕ) (f : ℕ → ℝ) := ∑ a ∈ range q, f a * rate q a

variable {q R p : ℕ} {s : Finset ℕ} {f : ℕ → ℝ}

lemma rate_eq (hq : 0 < q) (a : ℕ) :
    rate q a = if a.Coprime q then 1/(q.totient:ℝ) else 0 := by
  unfold rate
  split_ifs with h
  · have ht : (q.totient:ℝ) = q * ∏ p ∈ q.primeFactors, (1 - (p:ℝ)⁻¹) := by
      have he := congrArg (fun r : ℚ => (r:ℝ)) (Nat.totient_eq_mul_prod_factors q)
      push_cast at he
      exact he
    rw [ht,one_div,mul_inv,← prod_inv_distrib,div_eq_mul_inv,mul_comm (q:ℝ)⁻¹]
    congr 1
    refine prod_congr rfl fun p hp => ?_
    have ⟨hp',hd,_⟩ := Nat.mem_primeFactors.mp hp
    have hn : ¬p ∣ a := hp'.coprime_iff_not_dvd.mp (h.symm.coprime_dvd_left hd)
    have h1 := prime_two hp'
    have h2 : (0:ℝ) < p := by linarith
    have h3 : 0 < (p:ℝ)-1 := by linarith
    rw [localWeight,if_neg hn,← one_div (p:ℝ),
      show 1 - 1/(p:ℝ) = (p-1)/p by field_simp,inv_div]
    field_simp
    ring
  · obtain ⟨p,hp,ha,hq'⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    rw [prod_eq_zero (Nat.mem_primeFactors.mpr ⟨hp,hq',hq.ne'⟩)
      (by simp [localWeight,ha]),zero_div]

lemma expected_shift (hs : Good s) (h : ℕ) :
    expected (D s) (fun i => term s (i+h)) = main s h := by
  let F := fun p i => localWeight p (i+h) * (1 + localWeight p i)
  have hf (p) (_ : p ∈ s) : Per p (F p) := by
    intro i j he
    unfold F
    rw [local_per p he,local_per p (he.add_right h)]
  have he (p) (hp : p ∈ s) : (∑ i ∈ range p, F p i) / p = u p h := by
    have hl := hs p hp
    have ht : 0 < (p:ℝ)-1 := by linarith [prime_two hl]
    have hn : (0:ℝ) < p := by exact_mod_cast hl.pos
    have hg : ∑ i ∈ range p, localWeight p (i+h) = 0 := by
      simpa only [add_comm h] using (shift_sum (local_per p) h).trans (local_sum hl)
    have hh : ∑ i ∈ range p, F p i =
        ((∑ i ∈ range p, localWeight p (i+h)) - localWeight p h)*(p/((p:ℝ)-1)) := by
      have hh' : (∑ i ∈ range p, if i = 0 then localWeight p h else 0) = localWeight p h :=
        by simp [hl.pos]
      conv_rhs => lhs; rhs; rw [← hh']
      rw [← sum_sub_distrib,sum_mul]
      refine sum_congr rfl fun i hi => ?_
      unfold F
      by_cases hi0 : i = 0
      · simp [hi0,localWeight]
      have hnd : ¬p ∣ i := by
        rwa [Nat.dvd_iff_mod_eq_zero,Nat.mod_eq_of_lt (mem_range.mp hi)]
      rw [if_neg hi0,show localWeight p i = _ from if_neg hnd]
      field_simp
      ring
    rw [hh,hg,u]
    field_simp
    ring
  unfold expected rate
  simp only [hs.factors,term,← mul_div_assoc,← prod_mul_distrib]
  rw [← sum_div,prod_mean hs hf (dvd_refl _)]
  rw [mul_div_cancel_left₀ _ (by exact_mod_cast hs.pos.ne')]
  exact prod_congr rfl he

lemma term_mean_zero (hs : Good s) (hn : ¬s ⊆ q.primeFactors)
    (hq : 0 < q) (hf : Per q f) :
    ∑ i ∈ range (q*D s), term s i * f i = 0 := by
  obtain ⟨p,hp,ha⟩ := not_subset.mp hn
  have hl := hs p hp
  have hcop := hl.coprime_iff_not_dvd.mpr fun hd =>
    ha (Nat.mem_primeFactors.mpr ⟨hl,hd,hq.ne'⟩)
  let t := s.erase p
  have hnp : p ∉ t := notMem_erase _ _
  have ht := coprime_rest (hs.sub (erase_subset p s)) hl hnp
  have hg : Per (q*D t) (fun i => term t i * f i) :=
    fun _ _ he => congrArg₂ (· * ·) (term_per t (he.of_dvd (dvd_mul_left _ _)))
      (hf (he.of_dvd (dvd_mul_right _ _)))
  have he : s = insert p t := (insert_erase hp).symm
  have hd : D s = p*D t := by
    conv_lhs => rw [he,D,prod_insert hnp]
    rfl
  have hw (i) : term s i = localWeight p i * term t i := by
    conv_lhs => rw [he,term,prod_insert hnp]
    rfl
  simp_rw [hw,mul_assoc]
  rw [split_sum hl.pos (hcop.mul_right ht) (local_per p) hg
    (by rw [hd]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
    (by rw [hd]; exact mul_dvd_mul_left _ (dvd_mul_left _ _)),local_sum hl,zero_div,zero_mul]

lemma model_test (hq : 0 < q) (hr : q ≤ R) (hf : Per q f) (hb : ∀ i, |f i| ≤ 1) (t : ℕ) :
    |∑ i ∈ range t, model R (i+1) * f (i+1) - (t:ℝ) * expected q f| ≤ 2*(R:ℝ)^3 := by
  let A := fun s => ∑ i ∈ range t, term s (i+1) * f (i+1)
  let B := fun s => (∑ i ∈ range q, term s i * f i) / (q:ℝ)
  have sub : q.primeFactors.powerset ⊆ family R := by
    intro s h
    have hs := mem_powerset.mp h
    exact mem_family.mpr ⟨fun p hp => (Nat.mem_primeFactors.mp (hs hp)).1,
      (Nat.le_of_dvd hq ((prod_dvd_prod_of_subset _ _ id hs).trans
        (Nat.prod_primeFactors_dvd q))).trans hr⟩
  have hm : expected q f = ∑ s ∈ family R, if s ⊆ q.primeFactors then B s else 0 := by
    rw [← sum_filter,show (family R).filter (· ⊆ q.primeFactors) = q.primeFactors.powerset by
      ext s; simp only [mem_filter,← mem_powerset,and_iff_right_iff_imp]; exact fun h => sub h]
    unfold expected rate B
    simp_rw [prod_one_add,← mul_div_assoc,mul_sum, sum_div]
    rw [sum_comm]
    simp [term,mul_comm]
  have herr (s) (hh : s ∈ family R) :
      |A s - t * (if s ⊆ q.primeFactors then B s else 0)| ≤ 2*(R:ℝ)^2 := by
    obtain ⟨hs,hd⟩ := mem_family.mp hh
    have ht (i) : |term s i * f i| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_mul (hs.bound i) (hb i) (abs_nonneg _) zero_le_one).trans (by norm_num)
    have hr' : (q:ℝ) ≤ R := by exact_mod_cast hr
    split_ifs with h
    · have hdiv : D s ∣ q := (prod_dvd_prod_of_subset _ _ id h).trans (Nat.prod_primeFactors_dvd q)
      have hg : Per q (fun i => term s i * f i) :=
        fun _ _ he => congrArg₂ (· * ·) (term_per s (he.of_dvd hdiv)) (hf he)
      apply (period_error hq hg ht t).trans
      have h1 : (1:ℝ) ≤ q := by exact_mod_cast hq
      nlinarith
    · have hg : Per (q*D s) (fun i => term s i * f i) :=
        fun _ _ he => congrArg₂ (· * ·) (term_per s (he.of_dvd (dvd_mul_left _ _)))
          (hf (he.of_dvd (dvd_mul_right _ _)))
      have e := period_error (Nat.mul_pos hq hs.pos) hg ht t
      rw [term_mean_zero hs h hq hf,zero_div,Nat.cast_mul] at e
      refine e.trans ?_
      rw [sq]; gcongr
  simp_rw [model,sum_mul]
  rw [sum_comm,hm,mul_sum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  refine (sum_le_sum herr).trans ?_
  rw [sum_const,nsmul_eq_mul]
  calc
    _ ≤ (R:ℝ)*(2*(R:ℝ)^2) := by gcongr; exact card_family R
    _ = _ := by ring

end TupleTransfer.MeanSquare
