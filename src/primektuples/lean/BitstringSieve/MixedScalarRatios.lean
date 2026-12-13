import BitstringSieve.MixedProductMatrices

/-!
Finite steps of SCALAR_RATIOS.md. The geometry, analytic estimates
and asymptotic statements in that note are outside this module.
-/
open Finset
namespace BitstringSieve.Mixed.ScalarRatios

/-- All multiples of a pair of height m have multiplier at most J/m. -/
theorem height_bound (a b g J : ℕ) (hm : 0 < max a b)
    (ha : g*a ≤ J) (hb : g*b ≤ J) : g ≤ J / max a b := by
  apply (Nat.le_div_iff_mul_le hm).2
  rcases le_total a b with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

/-- Fourth moment on the graph of one ratio. -/
theorem fourth_subset {ι : Type*} (I : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ I, |f i|)^4 ≤ (I.card : ℝ)^3 * ∑ i ∈ I, f i^4 := by
  have h := pow_sum_le_card_mul_sum_pow (s := I) (f := fun i => |f i|)
    (fun i _ => abs_nonneg _) 3
  simpa [Even.pow_abs (by decide : Even 4)] using h

/-- The diagonal of a grouped square leaves only pairs in the same group. -/
theorem grouped_error {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (S : Finset ι) (labels : Finset κ) (l : ι → κ) (b : ι → ℝ)
    (hl : ∀ i ∈ S, l i ∈ labels) :
    (∑ a ∈ labels, (∑ i ∈ S, if l i = a then b i else 0)^2) - ∑ i ∈ S, b i^2 =
      ∑ i ∈ S, ∑ j ∈ S.erase i, if l i = l j then b i*b j else 0 := by
  rw [ProductMatrices.slice_square S labels l b hl, ← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [← add_sum_erase S _ hi, if_pos rfl, sq]
  ring

/-- The gap dependence disappears by changing variables u = h*j. -/
theorem gap_change {G : Type*} [CommGroup G] [Fintype G]
    (H : G → ℝ) (j k : G) :
    (∑ h, H (h*j)*H (h*k)) = ∑ u, H u*H (u*(k/j)) := by
  refine Fintype.sum_equiv (Equiv.mulRight j) _ _ fun h => ?_
  change H (h*j)*H (h*k) = H (h*j)*H (h*j*(k/j))
  rw [mul_assoc, mul_comm j (k/j), div_mul_cancel]

/-- Quadruples with equal ratios are the same as those with equal
cross products. This applies before counting integer lifts. -/
theorem cross_products {G : Type*} [CommGroup G] (j k a b : G) :
    k/j = b/a ↔ k*a = b*j := div_eq_div_iff_mul_eq_mul

/-- Regroup the weighted multiplicative energy by products. -/
theorem ratio_energy {ι G : Type*} [CommGroup G] [DecidableEq G] [Fintype G]
    (I : Finset ι) (v : ι → G) (b : ι → ℝ) :
    (∑ r : G, (∑ z ∈ I ×ˢ I, if v z.2 / v z.1 = r then b z.1*b z.2 else 0)^2) =
     ∑ r : G, (∑ z ∈ I ×ˢ I, if v z.2 * v z.1 = r then b z.1*b z.2 else 0)^2 := by
  rw [ProductMatrices.slice_square (I ×ˢ I) univ (fun z => v z.2 / v z.1)
        (fun z => b z.1*b z.2) (fun _ _ => mem_univ _),
      ProductMatrices.slice_square (I ×ˢ I) univ (fun z => v z.2 * v z.1)
        (fun z => b z.1*b z.2) (fun _ _ => mem_univ _)]
  simp only [sum_product, cross_products]
  conv_lhs =>
    rw [sum_comm]
    arg 2
    ext k
    rw [sum_comm]
  conv_lhs => rw [sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun k _ => ?_
  refine sum_congr rfl fun j _ => sum_congr rfl fun t _ => ?_
  split <;> ring

/-- A bound for the weighted product energy given a fibre bound. -/
theorem product_fibres {ι G : Type*} [DecidableEq G] [Fintype G]
    (I : Finset ι) (l : ι → G) (b : ι → ℝ) (D : ℕ)
    (hd : ∀ r, (I.filter fun z => l z = r).card ≤ D) :
    (∑ r : G, (∑ z ∈ I, if l z = r then b z else 0)^2) ≤
      D * ∑ z ∈ I, b z^2 := by
  calc
    _ ≤ ∑ r : G, (D : ℝ) * ∑ z ∈ I, if l z = r then b z^2 else 0 := by
      refine sum_le_sum fun r _ => ?_
      rw [← sum_filter, ← sum_filter]
      refine (sq_sum_le_card_mul_sum_sq ..).trans ?_
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd r) (by positivity)
    _ = _ := by rw [← mul_sum, sum_comm]; simp

/-- Cauchy after collecting the multiplicities of field ratios. -/
theorem ratio_cauchy {ι : Type*} (I : Finset ι) (m T : ι → ℝ) :
    (∑ i ∈ I, m i*|T i|)^2 ≤ (∑ i ∈ I, m i^2)*(∑ i ∈ I, T i^2) := by
  simpa only [sq_abs] using sum_mul_sq_le_sq_mul_sq I m (fun i => |T i|)

/-- An additive rectangle with distinct corners admits no signed
square-root sum equal to zero, in any odd characteristic. -/
theorem root_sum {F : Type*} [Field F] (a b c d : F) (h2 : (2 : F) ≠ 0)
    (hs : a^2+b^2 = c^2+d^2) (hc : a^2 ≠ c^2) (hd : a^2 ≠ d^2) :
    a+b+c+d ≠ 0 := by
  intro h
  have hp : (a+c)*(a+d) = 0 := by
    apply mul_left_cancel₀ h2
    linear_combination hs + (a-b+c+d)*h
  rcases mul_eq_zero.mp hp with he | he
  · apply hc
    linear_combination (a-c)*he
  · apply hd
    linear_combination (a-d)*he

/-- A nonzero sum of corners rules out a nontrivial scalar symmetry. -/
theorem no_symmetry {F : Type*} [Field F] (s r : F) (h : s ≠ 0)
    (he : r*s = s) : r = 1 :=
  mul_right_cancel₀ h (by simpa using he)

/-- Two translates of the same four weights cannot have the support
{0,2,4,5}. A positive translation would have to be 5. -/
theorem no_split (d : ℤ) (hp : 0 < d)
    (lo : d = 0 ∨ d = 2 ∨ d = 4 ∨ d = 5)
    (hi : 5-d = 0 ∨ 5-d = 2 ∨ 5-d = 4 ∨ 5-d = 5)
    (mid : d ≤ 2 ∨ 2+d ≤ 5) : False := by omega

/-- The weight polynomial of the endomorphism representation, shifted by 5. -/
theorem end_weights (x : ℤ) :
    (1+3*x^2+2*x^4+2*x^5)*(x^5+3*x^3+2*x+2) =
      18*x^5+4*(x^4+x^6)+9*(x^3+x^7)+6*(x^2+x^8)+
        2*(x+x^9)+2*(1+x^10) := by ring

/-- Tannakian dimension, tame dimensions at either end and generic rank. -/
theorem rank_budget :
    (18-1)+2*(4+9+6+2+2) = 8^2-1 ∧
    4+2*9+3*6+4*2+5*2 = 58 ∧ 2^8/2-Nat.choose 8 4 = 58 := by decide

/-- The two savings use height L = K^(1/3) and bilinear parameter 14. -/
theorem ratio_exponents :
    ((6:ℚ)*3+4)/4-6 = -1/2 ∧
    (-1:ℚ)/2+(5/4)/3 = -1/12 ∧
    ((3:ℚ)/4+7/(4*14)-1)/(2*14) = -1/224 := by norm_num

end BitstringSieve.Mixed.ScalarRatios
