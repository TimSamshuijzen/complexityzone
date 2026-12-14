import Multisets.PrimeWindows

/-!
# From analytic moment bounds to almost all prime products

The moment estimates in §§2–5 of One-and-two-columns.md are external
analytic inputs. This file states them for actual weighted prime sums.
It proves the exponent choice, passage from moments to exceptional sets,
removal of the other endpoint and the power-window conclusion.
-/

open Filter Topology Finset
open scoped Classical

namespace Multisets

/-- The parameter constraints in (4) are feasible precisely in this range. -/
theorem exponent_range (δ : ℝ) :
    (∃ κ l : ℝ, 3*δ < κ ∧ 3*κ < 2*l ∧ 2*l < 1/2 - 5*κ/2) ↔ δ < 1/33 := by
  constructor
  · rintro ⟨κ,l,h₁,h₂,h₃⟩
    linarith
  · intro h
    let κ := (3*δ+1/11)/2
    exact ⟨κ,(3*κ+(1/2-5*κ/2))/4, by unfold κ; linarith,
      by unfold κ; linarith, by unfold κ; linarith⟩

/-- External estimates, with all errors divided by H. The function M is
the fixed main-term profile (product density times the singular series).
The first two errors use the absolute and squared major-arc estimates.
The last is the minor-arc bound with an extra log to absorb its constant.
The translation of the bins may depend on the requested precision D. -/
def PrimeMoments (η δ κ : ℝ) : Prop :=
  ∃ (ρ c : ℝ) (w M : ℝ → ℝ), 0 < ρ ∧ ρ < 1/2 ∧ 0 < c ∧
    (∀ y, 0 ≤ w y ∧ w y ≤ 1) ∧
    (∀ y ∈ Set.Icc (η^2) ((1-η)^2), c ≤ M y) ∧
    ∀ D : ℕ, ∀ᶠ x : ℝ in atTop,
      ∃ (I : ℕ → Set ℕ) (u v z : PrimePair → ℝ),
        InWindow I (x^(1-δ)) ∧
        (∀ st ∈ primeBox x η,
          weightedCount w x ρ I st / x^(1-δ) =
            M ((st.1:ℝ) * st.2 / x^2) + u st + v st + z st) ∧
        (∑ st ∈ primeBox x η, (|u st| + v st ^ 2)) ≤ x^2 / Real.log x ^ D ∧
        (∑ st ∈ primeBox x η, z st ^ 2) ≤ x^2 * (Real.log x ^ 13 / x^(κ-3*δ))

/-- The missing circle-method input is separate from the prime number theorem. -/
def CircleEstimates : Prop :=
  ∀ η δ κ : ℝ, 0 < η → η < 1/2 → 0 < δ → 3*δ < κ → κ < 1/11 → PrimeMoments η δ κ

/-- The finite set where the unweighted count falls below c H / (log x)^3. -/
noncomputable def exceptional (x η ρ H c : ℝ) :=
  (primeBox x η).filter fun st => ((nearTriples x ρ H st).card : ℝ) < c*H / Real.log x ^ 3

def ManyTriples (η δ : ℝ) : Prop :=
  ∃ ρ c : ℝ, 0 < ρ ∧ ρ < 1/2 ∧ 0 < c ∧
    ∀ D : ℕ, ∀ᶠ x : ℝ in atTop,
      ((exceptional x η ρ (x^(1-δ)) c).card : ℝ) ≤ x^2 / Real.log x ^ D

variable {x η δ κ ρ H c : ℝ}

/-- The product of two normalized interior primes is in the domain of M. -/
private theorem band_product (hx : 1 < x) (hη : 0 < η)
    {st : PrimePair} (hst : st ∈ primeBox x η) :
    (st.1:ℝ) * st.2 / x^2 ∈ Set.Icc (η^2) ((1-η)^2) := by
  obtain ⟨hs,ht⟩ := mem_product.mp hst
  obtain ⟨hs₁,hs₂⟩ := (mem_filter.mp hs).2
  obtain ⟨ht₁,ht₂⟩ := (mem_filter.mp ht).2
  have hx0 : 0 < x := by linarith
  constructor
  · rw [le_div_iff₀ (by positivity), ← mul_pow, sq]
    exact mul_le_mul hs₁ ht₁ (by positivity) (by positivity)
  · rw [div_le_iff₀ (by positivity), ← mul_pow, sq]
    exact mul_le_mul hs₂ ht₂ (by positivity) (le_trans (Nat.cast_nonneg _) hs₂)

/-- If the sum of three errors is below -c/2, their combined cost is
bounded below by a positive constant independent of x. -/
private theorem error_cost {u v z : ℝ} (hc : 0 < c) (he : u+v+z < -c/2) :
    min (c/6) ((c/6)^2) ≤ |u| + v^2 + z^2 := by
  by_cases hu : u ≤ -c/6
  · exact (min_le_left _ _).trans (by linarith [neg_le_abs u, sq_nonneg v, sq_nonneg z])
  have hv : v ≤ -c/6 ∨ z ≤ -c/6 := by by_contra! h; linarith
  apply (min_le_right _ _).trans
  rcases hv with h | h
  · nlinarith [abs_nonneg u, sq_nonneg z, mul_nonneg
      (show 0 ≤ -v-c/6 by linarith) (show 0 ≤ -v+c/6 by linarith)]
  · nlinarith [abs_nonneg u, sq_nonneg v, mul_nonneg
      (show 0 ≤ -z-c/6 by linarith) (show 0 ≤ -z+c/6 by linarith)]

private theorem exceptional_cost {I : ℕ → Set ℕ} {w M : ℝ → ℝ} {u v z : PrimePair → ℝ}
    (hx : 1 < x) (hc : 0 < c) (hη : 0 < η) (hh : 0 < H)
    (hsmall : 2*Real.log x ^ 3 ≤ c/4 * H)
    (hw : ∀ y, 0 ≤ w y ∧ w y ≤ 1) (hm : ∀ y ∈ Set.Icc (η^2) ((1-η)^2), c ≤ M y)
    (hi : InWindow I H)
    (he : ∀ st ∈ primeBox x η, weightedCount w x ρ I st / H =
      M ((st.1:ℝ)*st.2/x^2) + u st + v st + z st) :
    ((exceptional x η ρ H (c/4)).card : ℝ) * min (c/6) ((c/6)^2) ≤
      (∑ st ∈ primeBox x η, (|u st| + v st ^ 2)) + ∑ st ∈ primeBox x η, z st ^ 2 := by
  rw [← sum_add_distrib, ← nsmul_eq_mul, ← sum_const]
  have hs : exceptional x η ρ H (c/4) ⊆ primeBox x η := filter_subset _ _
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs
    (fun _ _ _ => by positivity))
  apply sum_le_sum
  intro st hst
  obtain ⟨hst,hbad⟩ := mem_filter.mp hst
  have ht := ((mem_primesTo (by linarith : 0 ≤ x)).mp
    (mem_filter.mp (mem_product.mp hst).2).1).1
  have hu := weightedCount_le (ρ := ρ) (st := st) hx ht hi hw
  have hl := Real.log_pos hx
  rw [lt_div_iff₀ (by positivity)] at hbad
  have hlt : weightedCount w x ρ I st / H < c/2 := by
    rw [div_lt_iff₀ hh]
    linarith
  rw [he st hst] at hlt
  exact error_cost hc (by linarith [hm _ (band_product hx hη hst)])

theorem logPower_limit (d : ℕ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x : ℝ => Real.log x ^ d / x ^ a) atTop (𝓝 0) := by
  simpa only [Real.rpow_natCast] using
    (isLittleO_log_rpow_rpow_atTop (d:ℝ) ha).tendsto_div_nhds_zero

theorem manyTriples_of_moments (hη : 0 < η) (hd : δ < 1) (hk : 3*δ < κ)
    (h : PrimeMoments η δ κ) : ManyTriples η δ := by
  obtain ⟨ρ,c,w,M,hρ,hρ',hc,hw,hm,hest⟩ := h
  refine ⟨ρ,c/4,hρ,hρ',by positivity,?_⟩
  intro D
  let m := min (c/6) ((c/6)^2)
  have mpos : 0 < m := by unfold m; positivity
  have h1 := (logPower_limit 3 (sub_pos.mpr hd)).eventually_lt_const
    (show (0:ℝ) < c/8 by positivity)
  have h2 := (logPower_limit (13+D) (sub_pos.mpr hk)).eventually_lt_const
    (show (0:ℝ) < m/2 by positivity)
  filter_upwards [hest (D+1), h1, h2, eventually_gt_atTop 1,
    Real.tendsto_log_atTop.eventually (eventually_gt_atTop (2/m))] with x hex hsmall hminor hx hl
  obtain ⟨I,u,v,z,hi,he,hmaj,hmi⟩ := hex
  have hx0 : 0 < x := by linarith
  have hl0 := Real.log_pos hx
  have hh := Real.rpow_pos_of_pos hx0 (1-δ)
  rw [div_lt_iff₀ hh] at hsmall
  have hb := exceptional_cost hx hc hη hh (by linarith) hw hm hi he
  apply le_of_mul_le_mul_right _ mpos
  refine hb.trans ((add_le_add hmaj hmi).trans ?_)
  rw [pow_add] at hminor
  rw [div_lt_iff₀ mpos] at hl
  have ha : x^2 / Real.log x ^ (D+1) ≤ x^2 / Real.log x ^ D * (m/2) := by
    rw [pow_succ (Real.log x) D, ← div_div, div_le_iff₀ hl0, mul_assoc]
    exact le_mul_of_one_le_right (by positivity) (by linarith)
  have hb' : x^2 * (Real.log x ^ 13 / x^(κ-3*δ)) ≤ x^2 / Real.log x ^ D * (m/2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_assoc,
      div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_left hminor.le (by positivity)
  linarith

/-- Theorem 1 of the note, conditional on the explicit prime moment estimates. -/
theorem manyTriples (h : CircleEstimates) (hη : 0 < η) (hη' : η < 1/2)
    (hd : 0 < δ) (hd' : δ < 1/33) : ManyTriples η δ := by
  obtain ⟨κ,l,hk,hl,hl'⟩ := (exponent_range δ).mpr hd'
  exact manyTriples_of_moments hη (by linarith) hk (h η δ κ hη hη' hd hk (by linarith))

end Multisets
