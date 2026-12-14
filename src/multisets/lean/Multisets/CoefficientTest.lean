import Mathlib.Analysis.NormedSpace.HahnBanach.Separation
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Simultaneous approximation of finitely many complex coefficients

A perturbation of Hilbert norm at most R and pointwise errors of size at
most T have an exact dual criterion. The perturbation can be chosen from
the finite span of the testing vectors, even in an incomplete space.
-/

open Finset
open scoped InnerProductSpace ComplexConjugate

namespace Multisets

namespace CoefficientTest

variable {ι H : Type} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {R T : ℝ} {e : ι → ℂ} {v : ι → H}

private theorem coefficients (f : (ι → ℂ) →L[ℝ] ℝ) :
    ∃ c : ι → ℂ, ∀ y, f y = (∑ i, conj (c i) * y i).re := by
  classical
  let g : (ι → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.extendTo𝕜 (𝕜 := ℂ) f
  refine ⟨fun i => conj (g (Pi.single i 1)), fun y => ?_⟩
  have he : g y = ∑ i, conj (conj (g (Pi.single i 1))) * y i := by
    conv => lhs; rw [← univ_sum_single y, map_sum]
    apply sum_congr rfl
    intro i _
    have hi : Pi.single i (y i) = y i • (Pi.single i 1 : ι → ℂ) := by
      ext1 j
      by_cases hj : j = i
      · subst j; simp
      · simp [Pi.single_eq_of_ne hj]
    rw [hi,map_smul,smul_eq_mul,starRingEnd_self_apply,mul_comm]
  rw [← he]
  unfold g
  rw [ContinuousLinearMap.extendTo𝕜_apply]
  simp
  rfl

/-- Attainment of the support function of a Hilbert ball. -/
private theorem attain (z : H) (hr : 0 ≤ R) :
    ∃ h : H, ‖h‖ ≤ R ∧ ⟪z,h⟫_ℂ = ↑(R * ‖z‖) := by
  by_cases hz : z = 0
  · subst z; exact ⟨0,by simpa using hr,by simp⟩
  have hp := norm_pos_iff.mpr hz
  refine ⟨((R/‖z‖:ℝ):ℂ) • z,?_,?_⟩
  · rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),
      div_mul_cancel₀ _ hp.ne']
  rw [inner_smul_right,inner_self_eq_norm_sq_to_K]
  change ((R / ‖z‖ : ℝ) : ℂ) * (‖z‖:ℂ)^2 = _
  rw [← Complex.ofReal_pow,← Complex.ofReal_mul,sq,← mul_assoc,div_mul_cancel₀ _ hp.ne']

private theorem attain_box (c : ι → ℂ) (ht : 0 ≤ T) :
    ∃ u : ι → ℂ, ‖u‖ ≤ T ∧ (∑ i, conj (c i) * u i) = ↑(T * ∑ i, ‖c i‖) := by
  choose u hu he using fun i => attain (c i) ht
  refine ⟨u,(pi_norm_le_iff_of_nonneg ht).mpr hu,?_⟩
  rw [mul_sum,Complex.ofReal_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_comm,← RCLike.inner_apply]
  exact he i

/-- The polar inequality for the sum of an ellipsoid and a box. -/
def Tests (v : ι → H) (e : ι → ℂ) (R T : ℝ) : Prop :=
  ∀ c : ι → ℂ, ‖∑ i, conj (c i) * e i‖ ≤ R * ‖∑ i, c i • v i‖ + T * ∑ i, ‖c i‖

theorem necessary (h : H) (hr : ‖h‖ ≤ R)
    (ht : ∀ i, ‖e i - ⟪v i,h⟫_ℂ‖ ≤ T) : Tests v e R T := by
  intro c
  have he : (∑ i, conj (c i) * e i) = ⟪∑ i, c i • v i,h⟫_ℂ +
      ∑ i, conj (c i) * (e i - ⟪v i,h⟫_ℂ) := by
    rw [sum_inner,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [inner_smul_left,mul_sub,add_sub_cancel]
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [mul_comm R]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hr (norm_nonneg _))
  rw [mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [norm_mul,RCLike.norm_conj,mul_comm T]
  exact mul_le_mul_of_nonneg_left (ht i) (norm_nonneg _)

private theorem sufficient_finite [FiniteDimensional ℂ H] (hr : 0 ≤ R) (ht : 0 ≤ T)
    (h : Tests v e R T) :
    ∃ b : H, ‖b‖ ≤ R ∧ ∀ i, ‖e i - ⟪v i,b⟫_ℂ‖ ≤ T := by
  letI : ProperSpace H := FiniteDimensional.proper ℂ H
  let L : (H × (ι → ℂ)) →ₗ[ℂ] (ι → ℂ) :=
    { toFun := fun p i => ⟪v i,p.1⟫_ℂ + p.2 i
      map_add' := by intros; ext1 i; simp [inner_add_right]; ring
      map_smul' := by intros; ext1 i; simp [inner_smul_right,mul_add] }
  let K := Metric.closedBall (0:H) R ×ˢ Metric.closedBall (0:ι → ℂ) T
  have hc : Convex ℝ (L '' K) :=
    ((convex_closedBall _ _).prod (convex_closedBall _ _)).linear_image (L.restrictScalars ℝ)
  have hk : IsCompact (L '' K) :=
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).image
      L.continuous_of_finiteDimensional
  have he : e ∈ L '' K := by
    by_contra hn
    obtain ⟨f,r,hf,he⟩ := geometric_hahn_banach_closed_point hc hk.isClosed hn
    obtain ⟨c,fc⟩ := coefficients f
    obtain ⟨b,hb,hb'⟩ := attain (∑ i, c i • v i) hr
    obtain ⟨u,hu,hu'⟩ := attain_box c ht
    have hm : (b,u) ∈ K := by simpa [K,Metric.mem_closedBall] using And.intro hb hu
    have ha := hf _ (Set.mem_image_of_mem L hm)
    rw [fc] at ha he
    have hv : (∑ i, conj (c i) * L (b,u) i) =
        ⟪∑ i, c i • v i,b⟫_ℂ + ∑ i, conj (c i) * u i := by
      simp only [L,LinearMap.coe_mk,AddHom.coe_mk,mul_add,sum_add_distrib,sum_inner,
        inner_smul_left]
    rw [hv,hb',hu',Complex.add_re,Complex.ofReal_re,Complex.ofReal_re] at ha
    exact (not_le_of_gt (he.trans_le ((Complex.re_le_norm _).trans (h c)))) ha.le
  obtain ⟨⟨b,u⟩,hm,rfl⟩ := he
  have hm' : ‖b‖ ≤ R ∧ ‖u‖ ≤ T := by simpa [K,Metric.mem_closedBall] using hm
  refine ⟨b,hm'.1,fun i => ?_⟩
  change ‖⟪v i,b⟫_ℂ + u i - ⟪v i,b⟫_ℂ‖ ≤ T
  rw [add_sub_cancel_left]
  exact (pi_norm_le_iff_of_nonneg ht).mp hm'.2 i

/-- The witness is a finite linear combination of the testing vectors.
No completion of the space of admissible perturbations is required. -/
theorem sufficient (hr : 0 ≤ R) (ht : 0 ≤ T) (h : Tests v e R T) :
    ∃ d : ι → ℂ, ‖∑ i, d i • v i‖ ≤ R ∧
      ∀ i, ‖e i - ⟪v i,∑ j, d j • v j⟫_ℂ‖ ≤ T := by
  let W := Submodule.span ℂ (Set.range v)
  haveI : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (Set.finite_range v)
  let w (i) : W := ⟨v i,Submodule.subset_span (Set.mem_range_self i)⟩
  have he (c : ι → ℂ) : ((∑ i, c i • w i : W) : H) = ∑ i, c i • v i := by
    simp [Submodule.coe_sum,w]
  have hw : Tests w e R T := by
    intro c
    change _ ≤ R * ‖((∑ i, c i • w i : W) : H)‖ + _
    rw [he]
    exact h c
  obtain ⟨b,hb,hb'⟩ := sufficient_finite hr ht hw
  obtain ⟨d,hd⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp b.property
  refine ⟨d,?_⟩
  rw [hd]
  exact ⟨hb,hb'⟩

open scoped Pointwise in
/-- Each test may use a different minor-arc vector in the convex set K.
With any positive slack in the box radius, a single vector works for all
tests. No compactness of the space of continuous cutoffs is assumed. -/
theorem simultaneous {K : Set (ι → ℂ)} {t : ℝ} (hk : Convex ℝ K)
    (hr : 0 ≤ R) (ht : 0 ≤ t) (hlt : t < T)
    (h : ∀ c : ι → ℂ, ∃ d ∈ K,
      (∑ i, conj (c i) * (e i - d i)).re ≤ R * ‖∑ i, c i • v i‖ + t * ∑ i, ‖c i‖) :
    ∃ d ∈ K, Tests v (e - d) R T := by
  let L : H →ₗ[ℂ] (ι → ℂ) :=
    { toFun := fun b i => ⟪v i,b⟫_ℂ
      map_add' := by intros; ext1 i; simp [inner_add_right]
      map_smul' := by intros; ext1 i; simp [inner_smul_right] }
  let C := K + L '' (Metric.closedBall (0:H) R) + Metric.ball (0:ι → ℂ) T
  have hc : Convex ℝ C :=
    (hk.add ((convex_closedBall _ _).linear_image (L.restrictScalars ℝ))).add (convex_ball _ _)
  have ho : IsOpen C := IsOpen.add_left Metric.isOpen_ball
  have he : e ∈ C := by
    by_contra hn
    obtain ⟨f,hf⟩ := geometric_hahn_banach_open_point hc ho hn
    obtain ⟨c,fc⟩ := coefficients f
    obtain ⟨d,hd,hd'⟩ := h c
    obtain ⟨b,hb,hb'⟩ := attain (∑ i, c i • v i) hr
    obtain ⟨u,hu,hu'⟩ := attain_box c ht
    have hm : d + L b + u ∈ C := by
      refine Set.mem_add.mpr ⟨_,Set.mem_add.mpr ⟨d,hd,L b,Set.mem_image_of_mem L ?_,rfl⟩,
        u,?_,rfl⟩
      · simpa [Metric.mem_closedBall] using hb
      · simpa [Metric.mem_ball] using hu.trans_lt hlt
    have hi := hf _ hm
    rw [map_add,map_add,fc (L b),fc u,hu',Complex.ofReal_re] at hi
    have hv : (∑ i, conj (c i) * L b i) = ⟪∑ i, c i • v i,b⟫_ℂ := by
      simp only [L,LinearMap.coe_mk,AddHom.coe_mk,sum_inner,inner_smul_left]
    rw [hv,hb',Complex.ofReal_re,fc d,fc e] at hi
    simp only [mul_sub,sum_sub_distrib,Complex.sub_re] at hd'
    linarith
  obtain ⟨y,hy,u,hu,rfl⟩ := Set.mem_add.mp he
  obtain ⟨d,hd,w,⟨b,hb,rfl⟩,rfl⟩ := Set.mem_add.mp hy
  refine ⟨d,hd,necessary b (by simpa [Metric.mem_closedBall] using hb) ?_⟩
  have hu' : ‖u‖ < T := by simpa [Metric.mem_ball] using hu
  intro i
  change ‖d i + ⟪v i,b⟫_ℂ + u i - d i - ⟪v i,b⟫_ℂ‖ ≤ T
  rw [show d i + ⟪v i,b⟫_ℂ + u i - d i - ⟪v i,b⟫_ℂ = u i by ring]
  exact (pi_norm_le_iff_of_nonneg (ht.trans hlt.le)).mp hu'.le i

end CoefficientTest

end Multisets
