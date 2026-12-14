import Multisets.PrimeFourier

/-!
# Fourier errors in the moving intervals

The minor-arc bound costs one factor for the number of bins.
For an error in the product sum shared by all bins, summing over
offsets instead avoids this loss. See §§2 and 4 of the note.
-/

open Filter Topology Finset AddCircle
open scoped InnerProductSpace

namespace Multisets.PrimeFourier

variable {x η : ℝ}

/-- Bessel's inequality pulled back along a map with at most two
preimages per index. The sampled frequencies may be negative. -/
private theorem sampled_energy {ι : Type} (S : Finset ι) (f : ι → ℕ)
    (hf : ∀ m, (S.filter fun i => f i = m).card ≤ 2)
    (E : Signal) (d : ℤ) :
    (∑ i ∈ S, ‖⟪asL2 (fourier ((f i:ℤ) - d)), asL2 E⟫_ℂ‖^2) ≤ 2*‖asL2 E‖^2 := by
  let c (m : ℕ) := ‖⟪asL2 (fourier ((m:ℤ) - d)), asL2 E⟫_ℂ‖^2
  have hi : Function.Injective (fun m : ℕ => (m:ℤ) - d) :=
    fun m n he => Nat.cast_injective (sub_left_inj.mp he)
  have he : ∑ m ∈ S.image f, c m ≤ ‖asL2 E‖^2 :=
    (orthonormal_fourier.comp _ hi).sum_inner_products_le _
  rw [← sum_fiberwise_of_maps_to' (g := f) (t := S.image f)
    (fun i hi => mem_image_of_mem _ hi) c]
  apply le_trans _ (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2))
  rw [mul_sum]
  apply sum_le_sum
  intro m _
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hf m) (sq_nonneg _)

/-- Within a bin the shift polynomial is fixed. The sum over all bins
costs at most twice their number times the usual product energy bound. -/
theorem bins_energy {ι : Type} [DecidableEq ι] (hx : 1 < x) (w : ℝ → ℝ)
    (hw : ∀ t, |w t| ≤ 1) (bin : ℕ → ι) (A : ι → Signal) (U : ℝ)
    (hu : ∀ i ∈ (primeBand x η).image bin, ‖A i‖ ≤ U) :
    (∑ st ∈ primeBox x η, ‖coeff (A (bin st.1) * products w x) (st.1*st.2)‖^2)
      ≤ ((primeBand x η).image bin).card * (4 * U^2 * x^2 * Real.log x ^ 4) := by
  rw [← sum_fiberwise_of_maps_to (g := fun st : PrimePair => bin st.1) (s := primeBox x η)
    (t := (primeBand x η).image bin)
    (fun st h => mem_image_of_mem _ (mem_product.mp h).1), ← nsmul_eq_mul]
  apply sum_le_card_nsmul
  intro i hi
  let S := (primeBox x η).filter fun st => bin st.1 = i
  have hf (m : ℕ) : (S.filter fun st => st.1*st.2 = m).card ≤ 2 := by
    have h := ordered_products_le_two (show 0 < x by linarith)
      (S := S.filter fun st => st.1*st.2 = m) (η := η)
      ((filter_subset _ _).trans (filter_subset _ _))
      (T := {m}) (fun st hst => mem_singleton.mpr (mem_filter.mp hst).2)
    simpa using h
  have hb := sampled_energy S (fun st => st.1*st.2) hf (A i * products w x) 0
  simp only [sub_zero] at hb
  calc
    _ = ∑ st ∈ S, ‖coeff (A i * products w x) (st.1*st.2)‖^2 := by
      apply sum_congr rfl
      intro st hst
      rw [show bin st.1 = i from (mem_filter.mp hst).2]
    _ ≤ 2*‖asL2 (A i * products w x)‖^2 := hb
    _ ≤ 2*(U^2 * (2*x^2 * Real.log x ^ 4)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact (l2_product _ _).trans (mul_le_mul
        (pow_le_pow_left₀ (norm_nonneg _) (hu i hi) 2)
        (products_energy hx hw) (sq_nonneg _) (sq_nonneg _))
    _ = _ := by ring

/-- The two-to-one bound in §4. Three distinct first primes dividing
m would have product greater than x². Each first prime determines the
second one because t > 2. -/
theorem shifted_products_le_two (hx : 0 < x) (hl : 2 < η*x)
    (hc : x^2 < (η*x)^3) (m : ℕ) :
    ((primeBox x η).filter fun st => st.1*(st.2-2) = m).card ≤ 2 := by
  let S := (primeBox x η).filter fun st => st.1*(st.2-2) = m
  have facts (st : PrimePair) (hst : st ∈ S) :
      st.1.Prime ∧ η*x ≤ st.1 ∧ 2 < st.2 ∧ st.1 ∣ m ∧
        0 < m ∧ (m:ℝ) ≤ x^2 := by
    obtain ⟨hb,rfl⟩ := mem_filter.mp hst
    obtain ⟨hs,ht⟩ := mem_product.mp hb
    obtain ⟨ps,us⟩ := (mem_primesTo hx.le).mp (mem_filter.mp hs).1
    have ut := ((mem_primesTo hx.le).mp (mem_filter.mp ht).1).2
    have ht2 : 2 < st.2 := by exact_mod_cast hl.trans_le (mem_filter.mp ht).2.1
    refine ⟨ps,(mem_filter.mp hs).2.1,ht2,dvd_mul_right _ _,
      Nat.mul_pos ps.pos (Nat.sub_pos_of_lt ht2),?_⟩
    rw [Nat.cast_mul,sq]
    exact mul_le_mul us ((Nat.cast_le.mpr (Nat.sub_le _ _)).trans ut) (Nat.cast_nonneg _) hx.le
  have cop {a b : PrimePair} (ha : a ∈ S) (hb : b ∈ S) (hn : a ≠ b) :
      a.1.Coprime b.1 := by
    apply (Nat.coprime_primes (facts a ha).1 (facts b hb).1).mpr
    intro he
    have ht := (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
    rw [← he] at ht
    have ht' := Nat.mul_left_cancel (facts a ha).1.pos ht
    have ha' := (facts a ha).2.2.1
    have hb' := (facts b hb).2.2.1
    exact hn (Prod.ext he (by omega))
  by_contra! h
  obtain ⟨a,b,c,ha,hb,hc',hab,hac,hbc⟩ := two_lt_card_iff.mp h
  obtain ⟨_,la,_,da,hm,hu⟩ := facts a ha
  obtain ⟨_,lb,_,db,_⟩ := facts b hb
  obtain ⟨_,lc,_,dc,_⟩ := facts c hc'
  have hd := ((cop ha hb hab).mul_right (cop ha hc' hac)).mul_dvd_of_dvd_of_dvd da
    ((cop hb hc' hbc).mul_dvd_of_dvd_of_dvd db dc)
  apply not_le_of_gt hc
  have h0 : 0 ≤ η*x := by linarith
  calc
    _ = η*x * (η*x * (η*x)) := by ring
    _ ≤ (a.1:ℝ) * (b.1 * (c.1:ℝ)) :=
      mul_le_mul la (mul_le_mul lb lc h0 (Nat.cast_nonneg _)) (mul_nonneg h0 h0) (Nat.cast_nonneg _)
    _ ≤ (m:ℝ) := by exact_mod_cast Nat.le_of_dvd hm hd
    _ ≤ x^2 := hu

/-- The Fourier error from §4 evaluated at a given offset h. -/
noncomputable def offsetCoeff (E : Signal) (st : PrimePair) (h : ℕ) :=
  ⟪asL2 (fourier ((↑(st.1*(st.2-2)) : ℤ) - 2*h)), asL2 E⟫_ℂ

/-- A common discarded product term E, sampled at the moving offsets.
Any zero coefficients in u (for instance from the primality condition
or a cut to the bin) are allowed. -/
theorem offsets_energy (hx : 0 < x) (hl : 2 < η*x) (hc : x^2 < (η*x)^3)
    (E : Signal) (J : Finset ℕ) (u : PrimePair → ℕ → ℂ) (L : ℝ)
    (hu : ∀ st ∈ primeBox x η, ∀ h ∈ J, ‖u st h‖ ≤ L) :
    (∑ st ∈ primeBox x η, ‖∑ h ∈ J, u st h * offsetCoeff E st h‖^2)
      ≤ 2 * J.card^2 * L^2 * ‖asL2 E‖^2 := by
  let c (st : PrimePair) (h : ℕ) := ‖offsetCoeff E st h‖
  have he (h : ℕ) : (∑ st ∈ primeBox x η, c st h ^ 2) ≤ 2*‖asL2 E‖^2 :=
    sampled_energy _ _ (shifted_products_le_two hx hl hc) E (2*h)
  calc
    _ ≤ ∑ st ∈ primeBox x η, (J.card * L^2) * ∑ h ∈ J, c st h ^ 2 := by
      apply sum_le_sum
      intro st hst
      refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
      simp only [norm_mul]
      refine (sum_mul_sq_le_sq_mul_sq J (fun h => ‖u st h‖) (c st)).trans ?_
      apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ => sq_nonneg _)
      rw [← nsmul_eq_mul]
      exact sum_le_card_nsmul _ _ _ (fun h hh =>
        pow_le_pow_left₀ (norm_nonneg _) (hu st hst h hh) 2)
    _ ≤ J.card * L^2 * (J.card * (2*‖asL2 E‖^2)) := by
      rw [← mul_sum,sum_comm]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [← nsmul_eq_mul]
      exact sum_le_card_nsmul _ _ _ fun h _ => he h
    _ = _ := by ring

/-- The prime weights in the moving interval, indexed by a-s. -/
noncomputable def offsetWeight (x : ℝ) (I : ℕ → Set ℕ) (st : PrimePair) (h : ℕ) : ℂ := by
  classical
  exact if st.1+h ∈ primesTo x ∧ st.1+h ∈ I st.1 then (Real.log (st.1+h:ℕ) : ℂ) else 0

/-- The H² log² x loss in §4 with an explicit constant. All admissible
offsets are in the range from 0 to floor(3H), inclusive. -/
theorem moving_major_energy (hx : 1 < x) (hl : 2 < η*x) (hc : x^2 < (η*x)^3)
    {H : ℝ} (hh : 1 ≤ H) (E : Signal) (I : ℕ → Set ℕ) :
    (∑ st ∈ primeBox x η, ‖∑ h ∈ range (⌊3*H⌋₊+1),
      offsetWeight x I st h * offsetCoeff E st h‖^2)
      ≤ 32 * H^2 * Real.log x ^ 2 * ‖asL2 E‖^2 := by
  have hx0 : 0 < x := by linarith
  have hu (st : PrimePair) (h : ℕ) : ‖offsetWeight x I st h‖ ≤ Real.log x := by
    unfold offsetWeight
    split
    · rename_i hst
      obtain ⟨hp,hu⟩ := (mem_primesTo hx0.le).mp hst.1
      rw [Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hp.one_lt.le))]
      exact Real.log_le_log (Nat.cast_pos.mpr hp.pos) hu
    · rw [norm_zero]
      exact (Real.log_pos hx).le
  refine (offsets_energy hx0 hl hc E _ _ (Real.log x) (fun st _ h _ => hu st h)).trans ?_
  have hcard : ((range (⌊3*H⌋₊+1)).card : ℝ) ≤ 4*H := by
    rw [card_range,Nat.cast_add,Nat.cast_one]
    linarith [Nat.floor_le (show 0 ≤ 3*H by linarith)]
  calc
    _ ≤ 2 * (4*H)^2 * Real.log x ^ 2 * ‖asL2 E‖^2 := by gcongr
    _ = _ := by ring

end Multisets.PrimeFourier
