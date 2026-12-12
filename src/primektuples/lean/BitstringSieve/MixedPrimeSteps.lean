import BitstringSieve.MixedSharedPrime

/-!
Prime separations in the compressed cofactor row. See PRIME_STEPS.md
for the analytic estimates which connect the finite projections to
prime-weighted counts.
-/
open Finset Filter
open scoped Topology
namespace BitstringSieve.Mixed.PrimeSteps
noncomputable section

/-- Two allowed cofactors in the same row agree modulo six. The
offset h is represented by 2 or 4 modulo six. -/
theorem six (p n m h : ℕ) (hp : p % 6 = 1 ∨ p % 6 = 5)
    (hh : h % 6 = 2 ∨ h % 6 = 4)
    (hn : n % 6 = 1 ∨ n % 6 = 5) (hm : m % 6 = 1 ∨ m % 6 = 5)
    (h₁ : (p*n+h) % 6 = 1 ∨ (p*n+h) % 6 = 5)
    (h₂ : (p*m+h) % 6 = 1 ∨ (p*m+h) % 6 = 5) :
    n % 6 = m % 6 := by
  rw [Nat.add_mod, Nat.mul_mod] at h₁ h₂
  rcases hp with hp | hp <;> rw [hp] at h₁ h₂ <;> omega

/-- The measured local centering can use two autocorrelations. -/
theorem centered_lag (a b x y K : ℝ) :
    a*b - K*(a*y+x*b-x*y) = a*b - K*(a*b-(a-x)*(b-y)) := by ring

/-- A complete period of a nonconstant exponential vanishes. -/
theorem wave (z : ℂ) (M : ℕ) (hz : z^M = 1) :
    ∑ k ∈ range M, z^k = if z = 1 then (M : ℂ) else 0 := by
  by_cases he : z = 1
  · simp [he]
  · rw [if_neg he, geom_sum_eq he, hz, sub_self, zero_div]

/-- Ramanujan sums are sums over sets of primitive roots. Orthogonality
is stated for any two sets of roots of the common order M. -/
def waves (S : Finset ℂ) (k : ℕ) : ℂ := ∑ z ∈ S, z^k

theorem orthogonal (S T : Finset ℂ) (M : ℕ)
    (hs : ∀ z ∈ S, z^M = 1) (ht : ∀ z ∈ T, z^M = 1)
    (hn : ∀ z ∈ T, z ≠ 0) :
    (∑ k ∈ range M, waves S k * waves (T.image (fun z => z⁻¹)) k) =
      ((S ∩ T).card : ℂ) * M := by
  have hi : Set.InjOn (fun z : ℂ => z⁻¹) T := by
    intro x _ y _ h
    exact inv_injective h
  simp only [waves, sum_image hi, sum_mul]
  simp only [mul_sum, ← mul_pow]
  rw [sum_comm]
  have step (x : ℂ) (hx : x ∈ S) :
      (∑ k ∈ range M, ∑ y ∈ T, (x*y⁻¹)^k) = if x ∈ T then (M : ℂ) else 0 := by
    rw [sum_comm]
    have he (y : ℂ) (hy : y ∈ T) :
        (∑ k ∈ range M, (x*y⁻¹)^k) = if x = y then (M : ℂ) else 0 := by
      rw [wave _ _ (by rw [mul_pow, inv_pow, hs x hx, ht y hy, inv_one, mul_one]),
        ← div_eq_mul_inv]
      simp only [div_eq_one_iff_eq (hn y hy)]
    rw [sum_congr rfl he]
    simp
  rw [sum_congr rfl step, ← sum_filter]
  simp [filter_mem_eq_inter]

/-- Mean response when the reduced denominator divides the dilation. -/
theorem ramanujan_full (q k : ℕ) (S : Finset ℂ) (hq : q ∣ k)
    (hs : ∀ z ∈ S, z^q = 1) :
    waves S k = S.card := by
  obtain ⟨t, rfl⟩ := hq
  unfold waves
  rw [sum_congr rfl (g := fun _ => (1 : ℂ)) (fun z hz => by rw [pow_mul, hs z hz, one_pow])]
  simp

/-- A finite spectral expansion with a uniform error. -/
theorem project {ι κ : Type*} (I : Finset ι) (S : Finset κ)
    (T : ι → ℝ) (E : κ → ℝ) (A : ι → κ → ℝ) (e : ℝ)
    (he : ∀ i ∈ I, |T i - ∑ q ∈ S, A i q * E q| ≤ e) :
    |(∑ i ∈ I, T i) - ∑ q ∈ S, (∑ i ∈ I, A i q) * E q| ≤ I.card * e := by
  simp_rw [sum_mul]
  rw [sum_comm (s := S), ← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (by simpa using sum_le_sum he)

/-- The energy on the allowed classes splits into a row discrepancy
and the additional within-row imbalance. -/
theorem refine_row {ι : Type*} (S : Finset ι) (N : ι → ℝ) (w : ℝ)
    (hs : S.Nonempty) :
    (S.card : ℝ) * (∑ i ∈ S, (N i - w / S.card)^2) =
      ((∑ i ∈ S, N i) - w)^2 +
        (S.card : ℝ) * ∑ i ∈ S, (N i - (∑ j ∈ S, N j) / S.card)^2 := by
  have hc : (S.card : ℝ) ≠ 0 := by exact_mod_cast card_ne_zero.mpr hs
  have ident (b : ℝ) :
      (∑ i ∈ S, (N i - b)^2) =
      (∑ i ∈ S, (N i)^2) - 2 * (∑ i ∈ S, N i)*b + S.card*b^2 := by
    simp_rw [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
      sum_const, nsmul_eq_mul]
  rw [ident, ident]
  field_simp
  ring

/-- The row discrepancies cannot cancel in the projection. -/
theorem refine_lower {ι : Type*} (S : Finset ι) (N : ι → ℝ) (w : ℝ)
    (hs : S.Nonempty) :
    ((∑ i ∈ S, N i) - w)^2 ≤ (S.card : ℝ) * ∑ i ∈ S, (N i - w / S.card)^2 := by
  rw [refine_row S N w hs]
  exact le_add_of_nonneg_right (by positivity)

/-- Uncentered energy identity when only three classes modulo 5 are
allowed. Equality in the lower bound occurs at equal counts. -/
theorem five (x y z : ℝ) :
    5*(x^2+y^2+z^2)-(x+y+z)^2 = 2/3*(x+y+z)^2 +
      5/3*((x-y)^2+(y-z)^2+(z-x)^2) := by ring

theorem five_lower (x y z : ℝ) :
    2/3*(x+y+z)^2 ≤ 5*(x^2+y^2+z^2)-(x+y+z)^2 := by
  rw [five]
  exact le_add_of_nonneg_right (by positivity)

/-- Finite identity after subtracting the first moment with the
appropriate local multiplier. -/
theorem subtract_model {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    (d w : ℝ) (hs : S.Nonempty) (hw : w ≠ 0) :
    d * (∑ i ∈ S, (f i)^2) / w - d / S.card * (2*(∑ i ∈ S, f i)-w) =
      d / w * ∑ i ∈ S, (f i-w / S.card)^2 := by
  have hc : (S.card : ℝ) ≠ 0 := by exact_mod_cast card_ne_zero.mpr hs
  simp_rw [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
    sum_const, nsmul_eq_mul]
  field_simp
  ring

/-- The multipliers that are one on S and at least minus one on
the new frequencies T minus S pay at most one energy increment. -/
theorem increment {ι : Type*} [DecidableEq ι] (S T : Finset ι) (h : S ⊆ T)
    (a E : ι → ℝ) (ha : ∀ i ∈ S, a i = 1) (hl : ∀ i ∈ T, -1 ≤ a i)
    (he : ∀ i ∈ T, 0 ≤ E i) :
    2*(∑ i ∈ S, E i) - (∑ i ∈ T, E i) ≤ ∑ i ∈ T, a i * E i := by
  have hb : (∑ i ∈ S, (a i + 1)*E i) = 2*(∑ i ∈ S, E i) := by
    rw [mul_sum]
    exact sum_congr rfl fun i hi => by rw [ha i hi]; ring
  have ht : (∑ i ∈ S, (a i + 1)*E i) ≤ ∑ i ∈ T, (a i + 1)*E i :=
    sum_le_sum_of_subset_of_nonneg h (fun i hi _ =>
      mul_nonneg (by linarith [hl i hi]) (he i hi))
  rw [hb] at ht
  simp only [add_mul, one_mul, sum_add_distrib] at ht
  linarith

/-- Geometric weights telescope the loss through all successive
powers of a primorial. Index zero denotes the first power. -/
theorem geometric (E : ℕ → ℝ) (J : ℕ) :
    (∑ j ∈ range J, (2*E j-E (j+1))/2^(j+1)) = E 0 - E J / 2^J := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [sum_range_succ, ih, pow_succ]
    ring

theorem weighted_lower (E B : ℕ → ℝ) (J : ℕ)
    (h : ∀ j ∈ range J, 2*E j-E (j+1) ≤ B j) :
    E 0 ≤ (∑ j ∈ range J, B j/2^(j+1)) + E J / 2^J := by
  rw [← sub_le_iff_le_add, ← geometric]
  exact sum_le_sum fun j hj => div_le_div_of_nonneg_right (h j hj) (by positivity)

/-- A one-sided prime-step estimate and a vanishing comparison
error suffice for the nonnegative row variance. -/
theorem one_sided (V B E : ℕ → ℝ) (hv : ∀ n, 0 ≤ V n)
    (h : ∀ n, V n ≤ B n + E n)
    (he : Tendsto E atTop (𝓝 0)) (hb : Tendsto B atTop (𝓝 0)) :
    Tendsto V atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hb.add he) hv h

end
end BitstringSieve.Mixed.PrimeSteps
