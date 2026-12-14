import Multisets.PrimeCoverage

/-!
# The independent fixed-interval route of §6

This route uses one mean-square input on integers. It does not require
short prime intervals, moving bins or any power-window estimate.
-/

open Filter Topology Finset
open scoped Classical

namespace Multisets

/-- Only integers coprime to every small modulus are needed here. -/
noncomputable def roughInterior (x η : ℝ) :=
  (range (⌊x^2⌋₊ + 1)).filter fun n : ℕ =>
    η^2 ≤ n / x^2 ∧ n / x^2 ≤ (1-η)^2 ∧
    ∀ p : ℕ, p.Prime → p ∣ n → η*x ≤ p

/-- One coefficient for each integer m. No choice of its factors is involved. -/
noncomputable def fixedTriples (x η : ℝ) (m : ℕ) :=
  (primesTo x ×ˢ primesTo x ×ˢ primesTo x).filter fun q =>
    η*x/4 < (q.1:ℝ) ∧ (q.1:ℝ) ≤ η*x/2 ∧ m = 2*q.1 + q.2.1*q.2.2

noncomputable def fixedMass (w : ℝ → ℝ) (x η : ℝ) (m : ℕ) :=
  ∑ q ∈ fixedTriples x η m, tripleWeight w x q

/-- External mean-square estimate from the long-interval calculation.
The fixed positive profile M includes the interval length divided by x. -/
def FixedIntervalEstimate : Prop :=
  ∀ η : ℝ, 0 < η → η < 1/2 →
    ∃ (w M : ℝ → ℝ) (c : ℝ), 0 < c ∧ (∀ y ∈ Set.Icc (η^2) ((1-η)^2), c ≤ M y) ∧
      ∀ᶠ x : ℝ in atTop, (∑ m ∈ roughInterior x η,
        (fixedMass w x η m / x - M (m / x^2))^2) ≤ x^2 / Real.log x ^ 4

variable {x η : ℝ} {st : PrimePair}

private theorem band_facts (hx : 0 < x) {p : ℕ} (h : p ∈ primeBand x η) :
    p.Prime ∧ (p:ℝ) ≤ x ∧ η*x ≤ p ∧ (p:ℝ) ≤ (1-η)*x := by
  obtain ⟨hp,hl,hu⟩ := mem_filter.mp h
  obtain ⟨pp,hp'⟩ := (mem_primesTo hx.le).mp hp
  exact ⟨pp,hp',hl,hu⟩

private theorem product_rough (hx : 0 < x) (hη : 0 < η) (h : st ∈ primeBox x η) :
    st.1 * st.2 ∈ roughInterior x η := by
  obtain ⟨hs,ht⟩ := mem_product.mp h
  obtain ⟨ps,us,ls,hs⟩ := band_facts hx hs
  obtain ⟨pt,ut,lt,ht⟩ := band_facts hx ht
  simp only [roughInterior,mem_filter,mem_range,Nat.lt_succ_iff,
    Nat.le_floor_iff (sq_nonneg x),Nat.cast_mul]
  refine ⟨?_,?_,?_,?_⟩
  · rw [sq]; exact mul_le_mul us ut (by positivity) hx.le
  · rw [le_div_iff₀ (by positivity), ← mul_pow, sq]
    exact mul_le_mul ls lt (by positivity) (by positivity)
  · rw [div_le_iff₀ (by positivity), ← mul_pow, sq]
    exact mul_le_mul hs ht (by positivity) ((Nat.cast_nonneg _).trans hs)
  intro p pp hp
  rcases pp.dvd_mul.mp hp with h | h
  · rwa [(Nat.prime_dvd_prime_iff_eq pp ps).mp h]
  · rwa [(Nat.prime_dvd_prime_iff_eq pp pt).mp h]

/-- At most two ordered prime pairs give the same coefficient index. -/
theorem ordered_products_le_two (hx : 0 < x) {S : Finset PrimePair} {T : Finset ℕ}
    (hs : S ⊆ primeBox x η) (ht : ∀ st ∈ S, st.1 * st.2 ∈ T) :
    S.card ≤ 2*T.card := by
  let f (z : PrimePair) := (if z.1 ≤ z.2 then 0 else 1, z.1*z.2)
  rw [← card_range 2, ← card_product]
  apply card_le_card_of_injOn f
  · intro a ha
    exact mem_product.mpr ⟨mem_range.mpr (by unfold f; split <;> norm_num),ht a ha⟩
  rintro ⟨s,t⟩ h₁ ⟨u,v⟩ h₂ h
  obtain ⟨hs₁,ht₁⟩ := mem_product.mp (hs h₁)
  obtain ⟨hu₁,hv₁⟩ := mem_product.mp (hs h₂)
  have ps : s.Prime := (band_facts hx hs₁).1
  have pu : u.Prime := (band_facts hx hu₁).1
  have pv : v.Prime := (band_facts hx hv₁).1
  have he : s*t = u*v := congrArg Prod.snd h
  rcases ps.dvd_mul.mp (show s ∣ u*v by rw [← he]; exact dvd_mul_right _ _) with hd | hd
  · have := (Nat.prime_dvd_prime_iff_eq ps pu).mp hd
    subst u
    exact Prod.ext rfl (Nat.mul_left_cancel ps.pos he)
  · have := (Nat.prime_dvd_prime_iff_eq ps pv).mp hd
    subst v
    rw [mul_comm u s] at he
    have := Nat.mul_left_cancel ps.pos he
    subst u
    have hord : (if s ≤ t then 0 else 1 : ℕ) = if t ≤ s then 0 else 1 := congrArg Prod.fst h
    have hst : s = t := by split_ifs at hord <;> omega
    rw [hst]

private noncomputable def fixedMiss (x η : ℝ) :=
  (primeBox x η).filter (fun st => fixedTriples x η (st.1*st.2) = ∅)

private theorem fixedMiss_bound (hx : 1 < x) (hη : 0 < η) {c : ℝ} (hc : 0 < c)
    {w M : ℝ → ℝ} (hm : ∀ y ∈ Set.Icc (η^2) ((1-η)^2), c ≤ M y)
    (hl : 2/c^2 ≤ Real.log x)
    (he : (∑ m ∈ roughInterior x η,
      (fixedMass w x η m / x - M (m / x^2))^2) ≤ x^2 / Real.log x ^ 4) :
    ((fixedMiss x η).card : ℝ) ≤ x^2 / Real.log x ^ 3 := by
  let T := (roughInterior x η).filter (fun m => fixedTriples x η m = ∅)
  have hx0 : 0 < x := by linarith
  have hcard : (fixedMiss x η).card ≤ 2*T.card := by
    refine ordered_products_le_two (η := η) hx0 (filter_subset _ _) ?_
    intro st hst
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hst
    exact mem_filter.mpr ⟨product_rough hx0 hη h₁,h₂⟩
  have hsum : (T.card : ℝ) * c^2 ≤ x^2 / Real.log x ^ 4 := by
    have hs : T ⊆ roughInterior x η := filter_subset _ _
    rw [← nsmul_eq_mul, ← sum_const]
    refine le_trans ?_ ((sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)).trans he)
    apply sum_le_sum
    intro m hm'
    obtain ⟨hr,hz⟩ := mem_filter.mp hm'
    obtain ⟨h₁,h₂,_⟩ := (mem_filter.mp hr).2
    simp only [fixedMass,hz,sum_empty,zero_div,zero_sub,neg_sq]
    exact pow_le_pow_left₀ hc.le (hm _ ⟨h₁,h₂⟩) 2
  have hx' := Real.log_pos hx
  rw [div_le_iff₀ (by positivity)] at hl
  rw [le_div_iff₀ (by positivity)] at hsum ⊢
  have hcard' : ((fixedMiss x η).card : ℝ) ≤ 2*T.card := by exact_mod_cast hcard
  calc
    _ ≤ (Real.log x * c^2) * T.card * Real.log x ^ 3 := by
      exact mul_le_mul_of_nonneg_right
        (hcard'.trans (mul_le_mul_of_nonneg_right hl (by positivity))) (by positivity)
    _ = T.card * c^2 * Real.log x ^ 4 := by ring
    _ ≤ _ := hsum

theorem pairDensity_of_fixed (hp : PrimeScaling) (h : FixedIntervalEstimate) : PairDensity := by
  apply pairDensity_of_interior hp
  intro η hη hη'
  obtain ⟨w,M,c,hc,hm,he⟩ := h η hη hη'
  refine ⟨fun r => fixedMiss (rowPrime r) η,exception_ratio hp ?_,?_⟩
  · refine rowPrime_tendsto.eventually (p := fun x =>
      ((fixedMiss x η).card : ℝ) ≤ x^2 / Real.log x ^ 3) ?_
    filter_upwards [he,eventually_gt_atTop 1,
      Real.tendsto_log_atTop.eventually (eventually_ge_atTop (2/c^2))] with x hex hx hl
    exact fixedMiss_bound hx hη hc hm hl hex
  filter_upwards [eventually_ge_atTop 1] with r hr
  intro st hst he'
  have hx := Nat.cast_pos (α := ℝ) |>.mpr (rowPrime_prime hr).pos
  have hs := (band_facts hx (mem_product.mp hst).1).2.2.1
  have ht := (band_facts hx (mem_product.mp hst).2).2.2.1
  have hn : (fixedTriples (rowPrime r) η (st.1*st.2)).Nonempty :=
    nonempty_iff_ne_empty.mpr (fun hz => he' (mem_filter.mpr ⟨hst,hz⟩))
  obtain ⟨⟨a,b,d⟩,hq⟩ := hn
  obtain ⟨hm,_,ha,heq⟩ := mem_filter.mp hq
  rw [primesTo_row] at hm
  obtain ⟨hp,hbd⟩ := mem_product.mp hm
  obtain ⟨hb,hd⟩ := mem_product.mp hbd
  change (a:ℝ) ≤ η*rowPrime r/2 at ha
  have hpos := mul_pos hη hx
  exact ⟨a,hp,fun he => by rw [he] at ha; linarith,fun he => by rw [he] at ha; linarith,
    b,hb,d,hd,heq⟩

theorem diagonal_rates_of_fixed (hp : PrimeScaling) (h : FixedIntervalEstimate) :
    QuarterRate missTwoFraction ∧ QuarterRate missBothFraction := by
  have hd := pairDensity_of_fixed hp h
  exact ⟨missTwo_rate hd,missBoth_rate hd⟩

end Multisets
