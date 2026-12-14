import Multisets.FixedInterval
import Mathlib.Analysis.Fourier.AddCircle

/-!
# Fourier estimates for products of primes

All coefficients use Haar probability measure on ℝ/ℤ. The logarithmic
weights are the ones in fixedMass. Unique factorization bounds the
multiplicity at each product by two.
-/

open Filter Topology Finset AddCircle MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace Multisets.PrimeFourier

abbrev Signal := C(AddCircle (1:ℝ), ℂ)

noncomputable abbrev asL2 :=
  ContinuousMap.toLp (E := ℂ) 2 (@haarAddCircle (1:ℝ) inferInstance) ℂ

noncomputable def coeff (F : Signal) (m : ℕ) : ℂ :=
  ⟪asL2 (fourier (m:ℤ)), asL2 F⟫_ℂ

theorem coeff_eq (F : Signal) (m : ℕ) :
    coeff F m = fourierCoeff F (m:ℤ) := by
  rw [← fourierCoeff_toLp, ← fourierBasis_repr, HilbertBasis.repr_apply_apply, coe_fourierBasis]
  rfl

theorem bessel (F : Signal) (S : Finset ℕ) :
    (∑ m ∈ S, ‖coeff F m‖^2) ≤ ‖asL2 F‖^2 :=
  (orthonormal_fourier.comp (fun m : ℕ => (m:ℤ)) Nat.cast_injective).sum_inner_products_le
    (s := S) (asL2 F)

theorem l2_integral (F : Signal) :
    ‖asL2 F‖^2 = ∫ t : AddCircle (1:ℝ), ‖F t‖^2 ∂haarAddCircle := by
  have he := MeasureTheory.ContinuousMap.inner_toLp (@haarAddCircle (1:ℝ) inferInstance) F F
  simp only [inner_self_eq_norm_sq_to_K, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    integral_complex_ofReal] at he
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow]
  exact he

theorem l2_product (F G : Signal) :
    ‖asL2 (F*G)‖^2 ≤ ‖F‖^2 * ‖asL2 G‖^2 := by
  rw [l2_integral,l2_integral, ← integral_const_mul]
  apply integral_mono
  · exact (map_continuous (F*G)).norm.pow 2 |>.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · exact (continuous_const.mul ((map_continuous G).norm.pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  intro x
  simp only [ContinuousMap.mul_apply,norm_mul,mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (F.norm_coe_le_norm x) 2) (sq_nonneg _)

noncomputable def tone (a : ℝ) (n : ℕ) : Signal :=
  (a:ℂ) • fourier (n:ℤ)

theorem tone_mul (a b : ℝ) (m n : ℕ) :
    tone a m * tone b n = tone (a*b) (m+n) := by
  ext1 t
  simp only [tone,ContinuousMap.mul_apply,ContinuousMap.smul_apply,smul_eq_mul,
    Nat.cast_add,Complex.ofReal_mul,fourier_add]
  ring

theorem coeff_tone (a : ℝ) (m n : ℕ) :
    coeff (tone a n) m = if m = n then (a:ℂ) else 0 := by
  have he := orthonormal_iff_ite.mp (orthonormal_fourier (T := 1)) (m:ℤ) (n:ℤ)
  change ⟪asL2 (fourier (m:ℤ)),asL2 (fourier (n:ℤ))⟫_ℂ = _ at he
  rw [coeff,tone,map_smul,inner_smul_right,he]
  simp

theorem coeff_sum {ι : Type} (s : Finset ι) (f : ι → Signal) (m : ℕ) :
    coeff (∑ i ∈ s, f i) m = ∑ i ∈ s, coeff (f i) m := by
  simp only [coeff,map_sum,inner_sum]

noncomputable def pairWeight (w : ℝ → ℝ) (x : ℝ) (p : PrimePair) :=
  w (p.1 / x) * w (p.2 / x) * (Real.log p.1 * Real.log p.2)

noncomputable def products (w : ℝ → ℝ) (x : ℝ) : Signal :=
  ∑ p ∈ primesTo x ×ˢ primesTo x, tone (pairWeight w x p) (p.1*p.2)

noncomputable def shifts (x η : ℝ) : Signal :=
  ∑ a ∈ primesTo x,
    if η*x/4 < (a:ℝ) ∧ (a:ℝ) ≤ η*x/2 then tone (Real.log a) (2*a) else 0

/-- Exact circle-method identity. -/
theorem fixedMass_eq (w : ℝ → ℝ) (x η : ℝ) (m : ℕ) :
    coeff (shifts x η * products w x) m = (fixedMass w x η m : ℂ) := by
  rw [shifts,products,sum_mul,coeff_sum,fixedMass,fixedTriples,sum_filter,
    sum_product (primesTo x) (primesTo x ×ˢ primesTo x),
    Complex.ofReal_sum]
  apply sum_congr rfl
  intro a _
  rw [mul_sum,coeff_sum,Complex.ofReal_sum]
  apply sum_congr rfl
  rintro ⟨b,c⟩ _
  by_cases ha : η*x/4 < (a:ℝ) ∧ (a:ℝ) ≤ η*x/2
  · rw [if_pos ha,tone_mul,coeff_tone]
    simp only [ha.1,ha.2,true_and]
    by_cases h : m = 2*a + b*c
    · simp [h,pairWeight,tripleWeight]
      ring
    · simp [h]
  · rw [if_neg ha,zero_mul]
    simp only [coeff,map_zero,inner_zero_right]
    split
    · rename_i h
      exact (ha ⟨h.1,h.2.1⟩).elim
    · simp

variable {x : ℝ} {w : ℝ → ℝ}

private theorem weight_norm (hx : 1 < x) (hw : ∀ t, |w t| ≤ 1) {p : PrimePair}
    (hp : p ∈ primesTo x ×ˢ primesTo x) :
    ‖(pairWeight w x p:ℂ)‖ ≤ Real.log x ^ 2 := by
  have hl {a : ℕ} (ha : a ∈ primesTo x) : |Real.log a| ≤ Real.log x := by
    obtain ⟨pp,hle⟩ := (mem_primesTo (by linarith : 0 ≤ x)).mp ha
    rw [abs_of_nonneg (Real.log_nonneg (by exact_mod_cast pp.one_lt.le))]
    exact Real.log_le_log (Nat.cast_pos.mpr pp.pos) hle
  obtain ⟨ha,hb⟩ := mem_product.mp hp
  rw [Complex.norm_real,Real.norm_eq_abs,pairWeight,abs_mul,abs_mul,abs_mul,sq]
  exact (mul_le_of_le_one_left (by positivity)
    (mul_le_one₀ (hw _) (abs_nonneg _) (hw _))).trans
      (mul_le_mul (hl ha) (hl hb) (abs_nonneg _) (Real.log_pos hx).le)

theorem products_coeff_bound (hx : 1 < x) (hw : ∀ t, |w t| ≤ 1) (m : ℕ) :
    ‖coeff (products w x) m‖ ≤ 2 * Real.log x ^ 2 := by
  let S := (primesTo x ×ˢ primesTo x).filter (fun p => m = p.1*p.2)
  have hx0 : 0 < x := by linarith
  have hcard : S.card ≤ 2 := by
    have hs : S ⊆ primeBox x 0 := by
      have hb : primeBand x 0 = primesTo x := by
        unfold primeBand
        apply filter_true_of_mem
        intro p hp
        simpa using And.intro (Nat.cast_nonneg (α := ℝ) p) ((mem_primesTo hx0.le).mp hp).2
      rw [primeBox,hb]
      exact filter_subset _ _
    have := ordered_products_le_two hx0 hs (T := {m}) (fun p hp =>
      mem_singleton.mpr (mem_filter.mp hp).2.symm)
    simpa using this
  simp only [products,coeff_sum,coeff_tone,← sum_filter]
  apply (norm_sum_le _ _).trans
  refine (sum_le_card_nsmul S _ (Real.log x ^ 2) (fun p hp =>
    weight_norm hx hw (mem_filter.mp hp).1)).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (sq_nonneg _)

/-- Keep the prime count explicit so that the prime number theorem can
save two logarithms in the energy estimate. -/
theorem products_card_energy (hx : 1 < x) (hw : ∀ t, |w t| ≤ 1) :
    ‖asL2 (products w x)‖^2 ≤ 2*((primesTo x).card:ℝ)^2*Real.log x^4 := by
  let S := primesTo x ×ˢ primesTo x
  let B := products w x
  have he : ‖asL2 B‖^2 = ‖⟪asL2 (products w x),asL2 B⟫_ℂ‖ := by
    change _ = ‖⟪asL2 B,asL2 B⟫_ℂ‖
    rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _)]
  change ‖asL2 B‖^2 ≤ _
  rw [he,products,map_sum,sum_inner]
  apply (norm_sum_le _ _).trans
  refine (sum_le_card_nsmul S _ (Real.log x ^ 2 * (2 * Real.log x ^ 2)) ?_).trans ?_
  · intro p hp
    rw [tone,map_smul,inner_smul_left,norm_mul,RCLike.norm_conj]
    exact mul_le_mul (weight_norm hx hw hp) (products_coeff_bound hx hw _) (norm_nonneg _)
      (sq_nonneg _)
  rw [nsmul_eq_mul,show S.card = (primesTo x).card^2 by unfold S; rw [card_product,sq],
    Nat.cast_pow]
  exact le_of_eq (by ring)

/-- The unnormalized bilinear prime polynomial has second moment at
most 2 x² (log x)⁴. No distribution result is needed. -/
theorem products_energy (hx : 1 < x) (hw : ∀ t, |w t| ≤ 1) :
    ‖asL2 (products w x)‖^2 ≤ 2*x^2*Real.log x^4 := by
  have hcard : ((primesTo x).card:ℝ) ≤ x := by
    have hsub : primesTo x ⊆ Icc 1 ⌊x⌋₊ := by
      intro p hp
      obtain ⟨hle,pp⟩ := mem_filter.mp hp
      exact mem_Icc.mpr ⟨pp.one_lt.le,Nat.le_of_lt_succ (mem_range.mp hle)⟩
    have hc := card_le_card hsub
    rw [Nat.card_Icc] at hc
    exact (Nat.cast_le.mpr (show (primesTo x).card ≤ ⌊x⌋₊ by omega)).trans
      (Nat.floor_le (by linarith))
  refine (products_card_energy hx hw).trans ?_
  gcongr

end Multisets.PrimeFourier
