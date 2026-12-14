import BitstringSieve.LowPositive

/-!
See ROUGH_SIGNS.md. The two integrations by parts are hypotheses here.
We prove the integral inequality that makes the second shift negative,
some of the finite expansion, and the sign transfer.
-/
open MeasureTheory Set
namespace BitstringSieve.RoughSigns

/-- An interval of known values of the delay function gives a
lower bound on its energy and controls the possible loss near zero. -/
theorem energy (f : ℝ → ℝ) (hone : ∀ x ∈ Ioc (0:ℝ) 1, f x = 1)
    (hf : IntegrableOn (fun x => f x ^ 2) (Ioi (0:ℝ)))
    (hg : IntegrableOn (fun x => x/(1+x)*f x ^ 2) (Ioi (0:ℝ))) :
    1 ≤ (∫ x in Ioi (0:ℝ), f x ^ 2) ∧
    (∫ x in Ioi (0:ℝ), f x ^ 2) ≤ 6*(∫ x in Ioi (0:ℝ), x/(1+x)*f x ^ 2) := by
  let cut (a : ℝ) := (Ioc (0:ℝ) a).indicator (fun _ => (1:ℝ))
  have hi (a : ℝ) : IntegrableOn (cut a) (Ioi (0:ℝ)) := by
    have hc : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Ioc (0:ℝ) a) :=
      integrableOn_const.mpr (Or.inr measure_Ioc_lt_top)
    exact (hc.integrable_indicator measurableSet_Ioc).integrableOn
  have he (a : ℝ) (ha : 0 ≤ a) : (∫ x in Ioi (0:ℝ), cut a x) = a := by
    unfold cut
    rw [setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.mpr (show Ioc (0:ℝ) a ⊆ Ioi 0 from fun _ hx => hx.1),
      setIntegral_const, Real.volume_real_Ioc_of_le ha, smul_eq_mul]
    ring
  have h₀ : (∫ x in Ioi (0:ℝ), cut 1 x) ≤ (∫ x in Ioi (0:ℝ), f x ^ 2) := by
    refine setIntegral_mono_on (hi 1) hf measurableSet_Ioi fun x _ => ?_
    unfold cut
    by_cases h : x ∈ Ioc (0:ℝ) 1
    · rw [indicator_of_mem h, hone x h, one_pow]
    · rw [indicator_of_not_mem h]
      exact sq_nonneg _
  rw [he 1 (by norm_num)] at h₀
  refine ⟨h₀, ?_⟩
  have h₁ : (∫ x in Ioi (0:ℝ), f x ^ 2) ≤
      ∫ x in Ioi (0:ℝ), cut (1/2) x + 3*(x/(1+x)*f x ^ 2) := by
    refine setIntegral_mono_on hf ((hi (1/2)).add (hg.const_mul 3))
      measurableSet_Ioi fun x hx => ?_
    change 0 < x at hx
    unfold cut
    by_cases h : x ≤ 1/2
    · rw [indicator_of_mem (show x ∈ Ioc (0:ℝ) (1/2) from ⟨hx,h⟩),
        hone x ⟨hx,by linarith⟩, one_pow]
      exact le_add_of_nonneg_right (by positivity)
    · rw [indicator_of_not_mem (show x ∉ Ioc (0:ℝ) (1/2) from fun he => h he.2),
        zero_add, ← mul_assoc]
      have h' : (1:ℝ) ≤ 3*(x/(1+x)) := by
        rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
        linarith
      exact le_mul_of_one_le_left (sq_nonneg _) h'
  rw [integral_add (hi (1/2)) (hg.const_mul 3), integral_const_mul,
    he (1/2) (by norm_num)] at h₁
  linarith

theorem signs (f : ℝ → ℝ) (hone : ∀ x ∈ Ioc (0:ℝ) 1, f x = 1)
    (hf : IntegrableOn (fun x => f x ^ 2) (Ioi (0:ℝ)))
    (hg : IntegrableOn (fun x => x/(1+x)*f x ^ 2) (Ioi (0:ℝ)))
    (r₁ r₂ : ℝ)
    (h₁ : (∫ x in Ioi (0:ℝ), f x ^ 2) = 4*r₁)
    (h₂ : r₁ = 2*r₂ + 2*(∫ x in Ioi (0:ℝ), x/(1+x)*f x ^ 2)) :
    1/4 ≤ r₁ ∧ r₂ ≤ -1/24 := by
  obtain ⟨h,h'⟩ := energy f hone hf hg
  constructor <;> linarith

/-- Local diagonal term in the expectation over subsets.
A shared prime can be selected in the diagonal index or in neither copy. -/
theorem kernel {w : ℝ} (hw : 0 < w) :
    (w/(1+w))^2 * (1+1/w) = w/(1+w) := by
  field_simp
  ring

/-- Squared Fourier factor for the three possible roles in the edge sum. -/
theorem phase {x y a b : ℝ} (hx : x^2+y^2 = 1) (ha : a^2+b^2 = 1) :
    2*(((1+x)/2-a)^2+(y/2-b)^2) = 3+x-2*a-2*(x*a+y*b) := by
  linarith

/-- The unrestricted terms agree, leaving only the lost assignments. -/
theorem edge {ι : Type*} (S : Finset ι) (m : ℝ) (b : ι → ℝ)
    (h : ∑ i ∈ S, b i = S.card * m) (large : ι → Prop) [DecidablePred large] :
    (∑ i ∈ S, if large i then 0 else b i) -
      (∑ i ∈ S, if large i then 0 else m) =
        ∑ i ∈ S, if large i then m-b i else 0 := by
  have ht : (∑ i ∈ S, (b i-m)) = 0 := by
    rw [Finset.sum_sub_distrib, h, Finset.sum_const, nsmul_eq_mul, sub_self]
  rw [← Finset.sum_sub_distrib]
  conv_rhs => rw [← zero_add (∑ i ∈ S, if large i then m-b i else 0)]
  conv_rhs => lhs; rw [← ht]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split <;> ring

/-- Negative mass when the proxy is nonnegative is charged to the error. -/
theorem wrong_sign {u v c d s t : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hst : 0 ≤ s*t) : max (-(u*v)) 0 ≤ |u*v-(c*s)*(d*t)| := by
  have hp : 0 ≤ (c*s)*(d*t) := by
    rw [mul_mul_mul_comm]
    exact mul_nonneg (mul_nonneg hc hd) hst
  exact max_le (by linarith [neg_le_abs (u*v-(c*s)*(d*t))]) (abs_nonneg _)

theorem scales :
    (1:ℚ) - 2*(4/5) + 3*(4/5-3/5) = 0 ∧
    (7:ℚ)/2*(4/5-3/5)+4/5-2*(4/5) = -1/10 ∧
    (5:ℚ)/2*(4/5-3/5)+1-2*(4/5) = -1/10 ∧
    (3:ℚ)/2*(62/100) < 1 := by norm_num

end BitstringSieve.RoughSigns
