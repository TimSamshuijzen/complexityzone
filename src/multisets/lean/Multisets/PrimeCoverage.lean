import Multisets.PrimeEstimates
import Multisets.DistanceLimits

/-!
# From prime intervals to the whole diagonal

Only two prime estimates are needed for the unconditional-in-twins part
of the argument. They are supplied as parameters, never as axioms.
-/

open Filter Topology Finset
open scoped Classical

namespace Multisets

/-- Prime number theorem at fixed multiples of the row prime. -/
def PrimeScaling : Prop :=
  ∀ y : ℝ, 0 < y → Tendsto (fun r =>
    ((primesTo (y * rowPrime r)).card : ℝ) * Real.log (rowPrime r) / rowPrime r)
      atTop (𝓝 y)

theorem rowPrime_tendsto : Tendsto (fun r => (rowPrime r : ℝ)) atTop atTop := by
  apply tendsto_atTop_mono _ tendsto_natCast_atTop_atTop
  intro r
  exact Nat.cast_le.mpr ((strictMono_nat_of_lt_succ rowPrime_lt_succ).id_le r)

variable {η : ℝ} {r : ℕ}

private theorem scaling_one (h : PrimeScaling) :
    Tendsto (fun r : ℕ => (r:ℝ) * Real.log (rowPrime r) / rowPrime r) atTop (𝓝 1) := by
  refine (h 1 one_pos).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with r hr
  rw [one_mul, primesTo_row, card_rowPrimes hr]

theorem band_count_limit (h : PrimeScaling) {y : ℝ} (hy : 0 < y) :
    Tendsto (fun r => ((primesTo (y*rowPrime r)).card : ℝ) / r) atTop (𝓝 y) := by
  have he := (h y hy).div (scaling_one h) one_ne_zero
  rw [div_one] at he
  refine he.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with r hr
  have hp : (1:ℝ) < rowPrime r := by exact_mod_cast (rowPrime_prime hr).one_lt
  rw [Pi.div_apply, div_div_div_cancel_right₀ (by linarith : (rowPrime r:ℝ) ≠ 0),
    mul_div_mul_right _ _ (Real.log_pos hp).ne']

private theorem band_lower (hr : 1 ≤ r) (hη : 0 < η) :
    (primesTo ((1-η)*rowPrime r)).card ≤
    (primeBand (rowPrime r) η).card + (primesTo (η*rowPrime r)).card := by
  let x : ℝ := rowPrime r
  have hx : 0 < x := Nat.cast_pos.mpr (rowPrime_prime hr).pos
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro p hp
  by_cases he : 0 ≤ (1-η)*x
  · obtain ⟨hp,hle⟩ := (mem_primesTo he).mp hp
    by_cases h : η*x ≤ p
    · exact mem_union.mpr (Or.inl (mem_filter.mpr
        ⟨(mem_primesTo hx.le).mpr ⟨hp,by nlinarith⟩,h,hle⟩))
    · exact mem_union.mpr (Or.inr ((mem_primesTo (mul_pos hη hx).le).mpr ⟨hp,le_of_not_ge h⟩))
  · have hzero : ⌊(1-η)*x⌋₊ = 0 := Nat.floor_of_nonpos (le_of_not_ge he)
    obtain ⟨hlt,pp⟩ := mem_filter.mp hp
    have := mem_range.mp hlt
    change p < ⌊(1-η)*x⌋₊+1 at this
    have := pp.two_le
    omega

/-- Include the diagonal in every exceptional set so that repeated
factors do not require a separate multiplicity test. -/
noncomputable def uncovered (P : ℕ → PrimePair → Prop) (r : ℕ) :=
  (rowPrimes r ×ˢ rowPrimes r).filter (fun st => st.1 = st.2 ∨ ¬P r st)

/-- A nonexceptional product in the interior contributes an edge unless
it is on the diagonal, where we charge one possible exception per prime. -/
theorem uncovered_bound {P : ℕ → PrimePair → Prop} (hr : 1 ≤ r) {E : Finset PrimePair}
    (hgood : ∀ st ∈ primeBox (rowPrime r) η, st ∉ E → P r st) :
    (uncovered P r).card + (primeBand (rowPrime r) η).card ^ 2 ≤
    r^2 + r + E.card := by
  let U := rowPrimes r ×ˢ rowPrimes r
  let B := primeBox (rowPrime r) η
  let D := (rowPrimes r).image (fun p => (p,p))
  have hs : primeBand (rowPrime r) η ⊆ rowPrimes r := by
    unfold primeBand
    rw [primesTo_row]
    exact filter_subset _ _
  have sub : B ⊆ U := product_subset_product hs hs
  have h : uncovered P r ⊆ ((U \ B) ∪ D) ∪ E := by
    intro st hst
    obtain ⟨hu,hbad⟩ := mem_filter.mp hst
    by_cases hb : st ∈ B
    · rcases hbad with he | he
      · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr (mem_image.mpr
          ⟨st.1,(mem_product.mp hu).1,Prod.ext rfl he⟩))))
      · exact mem_union.mpr (Or.inr (Classical.byContradiction fun h => he (hgood st hb h)))
    · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨hu,hb⟩))))
  have h₁ := (card_le_card h).trans (card_union_le _ _)
  have h₂ := card_union_le (U \ B) D
  have h₃ : D.card ≤ r := card_image_le.trans (card_rowPrimes hr).le
  have h₄ := card_sdiff_add_card_eq_card sub
  have hU : U.card = r^2 := by unfold U; rw [card_product, card_rowPrimes hr, sq]
  have hB : B.card = (primeBand (rowPrime r) η).card^2 := by unfold B primeBox; rw [card_product,sq]
  change _ ≤ r^2 + r + E.card
  omega

theorem exception_ratio (h : PrimeScaling) {E : ℕ → Finset PrimePair}
    (he : ∀ᶠ r in atTop,
      ((E r).card : ℝ) ≤ (rowPrime r : ℝ)^2 / Real.log (rowPrime r) ^ 3) :
    Tendsto (fun r => ((E r).card : ℝ) / (r:ℝ)^2) atTop (𝓝 0) := by
  have ht := (Real.tendsto_log_atTop.comp rowPrime_tendsto).const_div_atTop 4
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards with r
    positivity
  filter_upwards [he, eventually_ge_atTop 1,
    (scaling_one h).eventually_const_lt (by norm_num : (1:ℝ)/2 < 1)] with r hE hr hp
  have hr0 : (0:ℝ) < r := by exact_mod_cast hr
  have hx : (1:ℝ) < rowPrime r := by exact_mod_cast (rowPrime_prime hr).one_lt
  have hx0 : (0:ℝ) < rowPrime r := by linarith
  have hl := Real.log_pos hx
  rw [lt_div_iff₀ hx0] at hp
  refine (div_le_div_of_nonneg_right hE (sq_nonneg _)).trans ?_
  change _ ≤ 4 / Real.log (rowPrime r)
  calc
    _ ≤ (2 * r * Real.log (rowPrime r))^2 / Real.log (rowPrime r)^3 / (r:ℝ)^2 := by
      gcongr
      linarith
    _ = _ := by field_simp; ring

/-- All but a vanishing fraction of the ordered pairs supply edges.
The exceptional sets may be different in each interior band. -/
theorem density_of_interior (hp : PrimeScaling) (P : ℕ → PrimePair → Prop)
    (hw : ∀ η : ℝ, 0 < η → η < 1/2 → ∃ E : ℕ → Finset PrimePair,
      Tendsto (fun r => ((E r).card : ℝ) / (r:ℝ)^2) atTop (𝓝 0) ∧
      ∀ᶠ r in atTop, ∀ st ∈ primeBox (rowPrime r) η, st ∉ E r → P r st) :
    Tendsto (fun r => ((uncovered P r).card : ℝ) / (r:ℝ)^2) atTop (𝓝 0) := by
  rw [tendsto_order]
  constructor
  · intro b hb
    filter_upwards with r
    exact hb.trans_le (by positivity)
  intro b hb
  let η := min (b/8) (1/4)
  have hη : 0 < η := by unfold η; positivity
  have hη' : η < 1/2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  obtain ⟨E,ht,hest⟩ := hw η hη hη'
  let A (r : ℕ) := ((primesTo ((1-η)*rowPrime r)).card : ℝ) / r -
    ((primesTo (η*rowPrime r)).card : ℝ) / r
  have ha : Tendsto A atTop (𝓝 (1-η-η)) :=
    (band_count_limit hp (by linarith : 0 < 1-η)).sub (band_count_limit hp hη)
  have h1 := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 1
  have hl := (((tendsto_const_nhds (x := (1:ℝ))).add h1).add ht).sub (ha.pow 2)
  have hb' : 1 + 0 + 0 - (1-η-η)^2 < b := by
    nlinarith [show η ≤ b/8 from min_le_left _ _,sq_nonneg η]
  filter_upwards [hl.eventually_lt_const hb', eventually_ge_atTop 1,
    ha.eventually_const_lt (by linarith : 0 < 1-η-η),hest] with r hlim hr har hgood
  have hr0 : (0:ℝ) < r := by exact_mod_cast hr
  have hbound := uncovered_bound hr hgood
  have hcast := Nat.cast_le (α := ℝ) |>.mpr hbound
  push_cast at hcast
  have hi : A r ≤ (primeBand (rowPrime r) η).card / (r:ℝ) := by
    unfold A
    rw [← sub_div, div_le_div_iff_of_pos_right hr0, sub_le_iff_le_add]
    exact_mod_cast band_lower hr hη
  refine lt_of_le_of_lt ?_ hlim
  rw [le_sub_iff_add_le]
  refine (add_le_add_left (pow_le_pow_left₀ har.le hi 2) _).trans ?_
  rw [div_pow, ← add_div]
  refine (div_le_div_of_nonneg_right hcast (sq_nonneg _)).trans ?_
  rw [add_div, add_div, div_self (by positivity : (r:ℝ)^2 ≠ 0)]
  have he : (r:ℝ) / (r:ℝ)^2 = 1 / r := by field_simp; ring
  rw [he]

theorem pairDensity_of_interior (hp : PrimeScaling)
    (hw : ∀ η : ℝ, 0 < η → η < 1/2 → ∃ E : ℕ → Finset PrimePair,
      Tendsto (fun r => ((E r).card : ℝ) / (r:ℝ)^2) atTop (𝓝 0) ∧
      ∀ᶠ r in atTop, ∀ st ∈ primeBox (rowPrime r) η, st ∉ E r → OffCenter r st.1 st.2) :
    PairDensity := density_of_interior hp (fun r st => OffCenter r st.1 st.2) hw

/-- Only the D = 3 instance of the window estimate is needed. -/
theorem pairDensity_of_windows (hp : PrimeScaling)
    (hw : ∀ η : ℝ, 0 < η → η < 1/2 → ∃ δ, ManyTriples η δ) : PairDensity := by
  apply pairDensity_of_interior hp
  intro η hη hη'
  obtain ⟨δ,ρ,c,_,_,hc,hest⟩ := hw η hη hη'
  refine ⟨fun r => exceptional (rowPrime r) η ρ ((rowPrime r:ℝ)^(1-δ)) c,
    exception_ratio hp (rowPrime_tendsto.eventually (hest 3)),?_⟩
  filter_upwards [eventually_ge_atTop 1] with r hr
  intro st hst he
  have hx : (1:ℝ) < rowPrime r := by exact_mod_cast (rowPrime_prime hr).one_lt
  have hh := Real.rpow_pos_of_pos (show (0:ℝ) < rowPrime r by linarith) (1-δ)
  have hl := Real.log_pos hx
  apply offCenter_of_near (ρ := ρ) hh
  apply Finset.card_pos.mp
  by_contra! hzero
  apply he
  exact mem_filter.mpr ⟨hst,by rw [Nat.eq_zero_of_le_zero hzero, Nat.cast_zero]; positivity⟩

theorem pairDensity_of_estimates (hp : PrimeScaling) (h : CircleEstimates) : PairDensity :=
  pairDensity_of_windows hp fun _ hη hη' =>
    ⟨1/66, manyTriples h hη hη' (by norm_num) (by norm_num)⟩

/-- The power approximation to the center, with no bin parameters. -/
def CloseShift (x ε : ℝ) (st : PrimePair) : Prop :=
  ∃ a ∈ primesTo x, ∃ b ∈ primesTo x, ∃ c ∈ primesTo x,
    st.1 * st.2 = 2*a + b*c ∧ a ≠ st.2 ∧ st.1 < a ∧
      (a:ℝ) - st.1 ≤ x^(32/33+ε)

/-- The factor 3 in the window can be absorbed in any positive slack. -/
theorem closeShift_bound (h : CircleEstimates) (hη : 0 < η) (hη' : η < 1/2)
    {ε : ℝ} (hε : 0 < ε) (D : ℕ) :
    ∀ᶠ x : ℝ in atTop,
      (((primeBox x η).filter (fun st => ¬ CloseShift x ε st)).card : ℝ) ≤
        x^2 / Real.log x ^ D := by
  let δ := 1/33 - min (ε/2) (1/66)
  have hd : 0 < δ := by unfold δ; linarith [min_le_right (ε/2) (1/66:ℝ)]
  have hd' : δ < 1/33 := sub_lt_self _ (by positivity)
  have hslack : 0 < 32/33+ε-(1-δ) := by
    unfold δ; linarith [min_le_left (ε/2) (1/66:ℝ)]
  obtain ⟨ρ,c,_,_,hc,hest⟩ := manyTriples h hη hη' hd hd'
  filter_upwards [hest D, eventually_gt_atTop 1,
    (tendsto_rpow_atTop hslack).eventually (eventually_ge_atTop 3)] with x he hx hl
  have hx0 : 0 < x := by linarith
  have hh := Real.rpow_pos_of_pos hx0 (1-δ)
  have hb : 3*x^(1-δ) ≤ x^(32/33+ε) := by
    have := mul_le_mul_of_nonneg_right hl hh.le
    rw [← Real.rpow_add hx0, sub_add_cancel] at this
    exact this
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) he
  intro st hst
  obtain ⟨hst,hbad⟩ := mem_filter.mp hst
  refine mem_filter.mpr ⟨hst,?_⟩
  have hempty : nearTriples x ρ (x^(1-δ)) st = ∅ := by
    apply eq_empty_iff_forall_not_mem.mpr
    rintro ⟨a,b,c⟩ hq
    obtain ⟨hq,h₁,h₂,h₃⟩ := mem_filter.mp hq
    obtain ⟨hm,heq⟩ := mem_filter.mp hq
    obtain ⟨ha,hbc⟩ := mem_product.mp hm
    obtain ⟨hb',hc'⟩ := mem_product.mp hbc
    apply hbad
    refine ⟨a,ha,b,(mem_filter.mp hb').1,c,(mem_filter.mp hc').1,heq,h₃,?_,h₂.trans hb⟩
    exact Nat.cast_lt.mp (sub_pos.mp (hh.trans_le h₁))
  rw [hempty, card_empty, Nat.cast_zero]
  have := Real.log_pos hx
  positivity

/-- The window conclusion holds outside a set of o(r²) ordered pairs
on the entire row, including factors arbitrarily near either boundary. -/
theorem closeShift_density (hp : PrimeScaling) (h : CircleEstimates) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun r => ((uncovered (fun i => CloseShift (rowPrime i) ε) r).card : ℝ)
      / (r:ℝ)^2) atTop (𝓝 0) := by
  apply density_of_interior hp
  intro η hη hη'
  refine ⟨fun r => (primeBox (rowPrime r) η).filter
    (fun st => ¬CloseShift (rowPrime r) ε st),exception_ratio hp
      (rowPrime_tendsto.eventually (closeShift_bound h hη hη' hε 3)),?_⟩
  filter_upwards with r
  intro st hst he
  exact Classical.byContradiction fun hn => he (mem_filter.mpr ⟨hst,hn⟩)

/-- All analytic dependencies of the two exponential rates in one statement. -/
theorem diagonal_rates (hp : PrimeScaling) (h : CircleEstimates) :
    QuarterRate missTwoFraction ∧ QuarterRate missBothFraction := by
  have hd := pairDensity_of_estimates hp h
  exact ⟨missTwo_rate hd, missBoth_rate hd⟩

end Multisets
