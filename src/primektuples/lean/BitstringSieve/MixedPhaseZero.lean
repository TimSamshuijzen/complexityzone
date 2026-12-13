import BitstringSieve.MixedMobiusSquares

/-!
Phase-zero alignment. See PHASE_ZERO.md. In particular we prove the
Cesàro limit for finite complex power sums used in the orbit argument.
The geometric and analytic number theory inputs are outside Lean.
-/
open Finset Filter
open scoped Topology ComplexConjugate
namespace BitstringSieve.Mixed.PhaseZero

/-- The ratio of the two anchor labels embeds the set of good directions. -/
theorem anchor_injection {F : Type*} [Field F] (x y u v a b : F)
    (hdet : x*v ≠ y*u) (ha : u+a*v ≠ 0) (hb : u+b*v ≠ 0)
    (h : (x+a*y)/(u+a*v) = (x+b*y)/(u+b*v)) : a = b := by
  have he := (div_eq_div_iff ha hb).mp h
  have hz : (x*v-y*u)*(b-a) = 0 := by linear_combination he
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hdet))).symm

/-- A common anchor label and a fixed direction determine the coordinates
of a shape from the four labels at its two adjacent pairs of cells. -/
theorem recover_shape {F : Type*} [Field F] (x y X Y U V t : F) (ht : t ≠ 0) :
    (x, y, X, Y, U, V) =
    (x, y, (X+t*y)-t*y, ((x+t*Y)-x)/t, (U+t*y)-t*y, ((x+t*V)-x)/t) := by
  simp [ht]

/-- Energy centered on the nonprincipal characters. -/
theorem centered {ι : Type*} (I : Finset ι) (e b : ι → ℝ)
    (a m e₀ b₀ : ℝ) (he : ∑ i ∈ I, e i = I.card*a)
    (hb : ∑ i ∈ I, b i = -b₀) :
    e₀*b₀ + ∑ i ∈ I, e i*b i =
      (e₀-a)*b₀ + ∑ i ∈ I, (e i-a)*(b i-m) := by
  simp only [sub_mul, mul_sub, sum_sub_distrib, ← sum_mul, ← mul_sum,
    sum_const, nsmul_eq_mul, he, hb]
  ring

/-- A nonconstant geometric progression on the closed unit disk has
bounded partial sums, including when its length is zero. -/
theorem geometric_bound (z : ℂ) (hz : ‖z‖ ≤ 1) (hne : z ≠ 1) (n : ℕ) :
    ‖∑ j ∈ range n, z^j‖ ≤ 2 / ‖z-1‖ := by
  rw [le_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hne)), ← norm_mul, geom_sum_mul]
  have h := pow_le_one₀ (norm_nonneg z) hz (n := n)
  have g := norm_sub_le (z^n) 1
  rw [norm_pow, norm_one] at g
  linarith

/-- Normalized geometric sums converge to the indicator of frequency one. -/
theorem geometric_mean (z : ℂ) (hz : ‖z‖ ≤ 1) :
    Tendsto (fun n : ℕ => (∑ j ∈ range n, z^j)/(n : ℂ))
      atTop (𝓝 (if z = 1 then 1 else 0)) := by
  split
  · subst z
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    simp [Nat.ne_of_gt hn]
  · rename_i hne
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _)
      (g := fun n : ℕ => (2 / ‖z-1‖)/(n : ℝ)) ?_
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    intro n
    rw [norm_div, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (geometric_bound z hz hne n) (by positivity)

/-- After equal bases have been combined, the terms of modulus one
contribute their squared coefficients to the power mean. -/
theorem power_mean {ι : Type*} (I : Finset ι) (c z : ι → ℂ)
    (hz : ∀ i ∈ I, ‖z i‖ ≤ 1) (hinj : Set.InjOn z (I : Set ι)) :
    Tendsto (fun n : ℕ => (∑ r ∈ range n,
        (∑ i ∈ I, c i*z i^r)*conj (∑ i ∈ I, c i*z i^r))/(n : ℂ))
      atTop (𝓝 (∑ i ∈ I, if ‖z i‖ = 1 then c i*conj (c i) else 0)) := by
  classical
  have hsame (i : ι) (hi : i ∈ I) (j : ι) (hj : j ∈ I) :
      z i * conj (z j) = 1 ↔ j = i ∧ ‖z i‖ = 1 := by
    constructor
    · intro he
      have hh := congrArg norm he
      simp only [norm_mul, Complex.norm_conj, norm_one] at hh
      have h₁ : ‖z i‖ = 1 := le_antisymm (hz i hi)
        (by nlinarith [mul_le_mul_of_nonneg_left (hz j hj) (norm_nonneg (z i))])
      have h₂ : z i * conj (z i) = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h₁]; norm_num
      have hn : z i ≠ 0 := norm_ne_zero_iff.mp (by rw [h₁]; norm_num)
      exact ⟨hinj hj hi ((starRingEnd ℂ).injective (mul_left_cancel₀ hn (he.trans h₂.symm))), h₁⟩
    · rintro ⟨rfl,h⟩
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h]; norm_num
  have hex (n : ℕ) : (∑ r ∈ range n,
      (∑ i ∈ I, c i*z i^r)*conj (∑ i ∈ I, c i*z i^r))/(n : ℂ) =
      ∑ i ∈ I, ∑ j ∈ I, (c i * conj (c j)) *
        ((∑ r ∈ range n, (z i * conj (z j))^r)/(n : ℂ)) := by
    simp only [map_sum, map_mul, map_pow, sum_mul_sum]
    rw [sum_comm, sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm, sum_div]
    refine sum_congr rfl fun j _ => ?_
    rw [← mul_div_assoc, mul_sum]
    congr 1
    refine sum_congr rfl fun r _ => ?_
    rw [mul_pow]; ring
  simp_rw [hex]
  refine tendsto_finset_sum _ fun i hi => ?_
  have h := tendsto_finset_sum I (fun j hj =>
    (geometric_mean (z i * conj (z j)) (by
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_one₀ (hz i hi) (norm_nonneg _) (hz j hj))).const_mul (c i * conj (c j)))
  convert h using 2
  rw [sum_eq_single_of_mem i hi]
  · simp [hsame i hi i hi]
  · intro j hj hji
    simp [hsame i hi j hj, hji]

/-- The number of conjugate frequencies with at least one unit of
limiting squared mass is bounded by the available budget. -/
theorem orbit_budget {ι : Type*} (I : Finset ι) (v : ℕ → ι → ℝ) (L : ι → ℝ)
    (B : ℝ) (hv : ∀ i ∈ I, Tendsto (fun r => v r i) atTop (𝓝 (L i)))
    (hL : ∀ i ∈ I, 1 ≤ L i) (hB : ∀ᶠ r in atTop, ∑ i ∈ I, v r i ≤ B) :
    (I.card : ℝ) ≤ B := by
  have h : (I.card : ℝ) ≤ ∑ i ∈ I, L i := by
    simpa using sum_le_sum hL
  exact h.trans (le_of_tendsto (tendsto_finset_sum I hv) hB)

/-- Absolute mass on an arbitrary subset by two applications of Cauchy. -/
theorem fourth_subset {ι : Type*} (I : Finset ι) (b : ι → ℝ) :
    (∑ i ∈ I, |b i|)^4 ≤ (I.card : ℝ)^3 * ∑ i ∈ I, b i^4 := by
  have h := sum_mul_sq_le_sq_mul_sq I (fun _ => (1:ℝ)) (fun i => |b i|)
  have g := sum_mul_sq_le_sq_mul_sq I (fun _ => (1:ℝ)) (fun i => b i^2)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, sq_abs] at h g
  simp only [← pow_mul, show 2*2 = 4 by decide] at g
  have hh := pow_le_pow_left₀ (sq_nonneg _) h 2
  rw [← pow_mul, mul_pow, show 2*2 = 4 by decide] at hh
  exact hh.trans ((mul_le_mul_of_nonneg_left g (sq_nonneg _)).trans_eq (by ring))

/-- The exponents in the complete moment, centered bound and sparse terms. -/
theorem exponents :
    (2:ℚ)-8-12+12+6 = 0 ∧
    (2:ℚ)-8-12+10+8 = 0 ∧
    (2:ℚ)-8-12+6+12 = 0 ∧
    (2:ℚ)-8-12+54/5+8 = 4/5 ∧
    (2:ℚ)/3*4-7/9 = 17/9 ∧
    (3:ℚ)/2*(17/9) = 17/6 ∧
    (17:ℚ)/12-2 = -7/12 ∧
    (4:ℚ)/5+3-4 = -1/5 ∧
    (3:ℚ)/4*(4/3)+3-4 = 0 := by norm_num

end BitstringSieve.Mixed.PhaseZero
