import BitstringSieve.MixedPrimeSteps

/-!
The finite identities used for a single primorial power in FIXED_POWER.md.
The Fourier approximation to a prime step and the sieve bound are external.
-/
open Finset
namespace BitstringSieve.Mixed.FixedPower
noncomputable section

/-- On one digit the transition excludes exactly the starting value. -/
theorem off_diagonal {ι : Type*} [DecidableEq ι] (S : Finset ι) (x : ι)
    (hx : x ∈ S) (v : ι → ℝ) (hv : ∑ i ∈ S, v i = 0) :
    (∑ i ∈ S.erase x, v i) / (S.card - 1 : ℝ) =
      -(v x) / (S.card - 1 : ℝ) := by
  rw [sum_erase_eq_sub hx, hv, zero_sub]

/-- The kernel of the projection orthogonal to the constant digit. -/
def contrast {ι : Type*} [DecidableEq ι] (S : Finset ι) (x y : ι) : ℝ :=
  (if x = y then (S.card : ℝ) else 0) - 1

theorem contrast_sum {ι : Type*} [DecidableEq ι] (S : Finset ι) (x : ι)
    (hx : x ∈ S) : ∑ u ∈ S, contrast S x u = 0 := by
  simp [contrast, sum_sub_distrib, hx]

theorem gram_digit {ι : Type*} [DecidableEq ι] (S : Finset ι) (x y : ι)
    (hx : x ∈ S) (hy : y ∈ S) :
    (∑ u ∈ S, contrast S x u * contrast S y u) = S.card * contrast S x y := by
  have he (u : ι) : contrast S x u * contrast S y u =
      (if y = u then S.card * contrast S x u else 0) - contrast S x u := by
    unfold contrast
    split_ifs <;> ring
  simp_rw [he]
  rw [sum_sub_distrib, contrast_sum S x hx, sub_zero]
  simp [hy]

/-- At a prime outside the primorial, exactly two of the possible
digits are forbidden. This is the local mean of the edge weight. -/
theorem outside (l : ℝ) (hl : 5 ≤ l) :
    l/(l-1) * ((l-3)/(l-2)) = 1 - 2/((l-1)*(l-2)) := by
  have h1 : l-1 ≠ 0 := by linarith
  have h2 : l-2 ≠ 0 := by linarith
  field_simp
  ring

/-- The factor on an ordered pair after the local mean is removed. -/
theorem legal_digit {ι : Type*} [DecidableEq ι] (S : Finset ι) (x y : ι)
    (h : (S.card : ℝ) ≠ 1) :
    1 - contrast S x y / (S.card - 1 : ℝ) =
      if x = y then 0 else (S.card : ℝ) / (S.card - 1 : ℝ) := by
  unfold contrast
  have hn := sub_ne_zero.mpr h
  split_ifs <;> field_simp

/-- A sum of products over all ordered pairs is a sum of squares. -/
theorem gram_energy {ι α : Type*} (I : Finset ι) (A : Finset α)
    (v : ι → α → ℝ) :
    (∑ i ∈ I, ∑ j ∈ I, ∑ a ∈ A, v i a * v j a) =
      ∑ a ∈ A, (∑ i ∈ I, v i a)^2 := by
  simp_rw [pow_two, sum_mul, mul_sum]
  rw [sum_comm (s := A)]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]

/-- Expanding the transition by the set of nonconstant digits. -/
theorem expand_digits {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (c m : ι → ℝ) :
    (∏ i ∈ S, (1 - c i / m i)) =
      ∑ T ∈ S.powerset, (∏ i ∈ T, (-1 : ℝ) / m i) * ∏ i ∈ T, c i := by
  have hh (i : ι) : 1 - c i / m i = (-1 : ℝ) / m i * c i + 1 := by ring
  simp_rw [hh]
  rw [prod_add]
  simp [prod_mul_distrib]

/-- Each observed hit paired with itself contributes zero after
all digit terms have been added. -/
theorem self_pair {ι : Type*} [DecidableEq ι] (S : Finset ι) (hs : S.Nonempty)
    (m : ι → ℝ) (hm : ∀ i ∈ S, m i ≠ 0) :
    (∑ T ∈ S.powerset, (∏ i ∈ T, (-1 : ℝ) / m i) * ∏ i ∈ T, m i) = 0 := by
  rw [← expand_digits]
  obtain ⟨i, hi⟩ := hs
  exact prod_eq_zero hi (by rw [div_self (hm i hi), sub_self])

/-- The total energy includes the parent. The signed value agrees
on the parent and has coefficients in [-1,1] elsewhere. -/
theorem sandwich {ι : Type*} (S : Finset ι) (a E : ι → ℝ) (v : ℝ)
    (hv : 0 ≤ v) (ha : ∀ i ∈ S, |a i| ≤ 1) (he : ∀ i ∈ S, 0 ≤ E i) :
    2*v - (v + ∑ i ∈ S, E i) ≤ v + ∑ i ∈ S, a i * E i ∧
    |v + ∑ i ∈ S, a i * E i| ≤ v + ∑ i ∈ S, E i := by
  have hb : |∑ i ∈ S, a i * E i| ≤ ∑ i ∈ S, E i := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
    intro i hi
    rw [abs_mul, abs_of_nonneg (he i hi)]
    exact mul_le_of_le_one_left (he i hi) (ha i hi)
  constructor
  · linarith [(abs_le.mp hb).1]
  · exact (abs_add_le ..).trans (by rw [abs_of_nonneg hv]; exact add_le_add_left hb _)

/-- The only unit loss is the binary digit. All remaining terms
with at least one other digit have absolute coefficient at most 1/2. -/
theorem binary_error {ι : Type*} (S : Finset ι) (a E : ι → ℝ)
    (v b : ℝ) (ha : ∀ i ∈ S, |a i| ≤ 1/2) (he : ∀ i ∈ S, 0 ≤ E i) :
    |(v - b + ∑ i ∈ S, a i * E i) - (v - b)| ≤ (∑ i ∈ S, E i)/2 := by
  rw [add_sub_cancel_left, sum_div]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro i hi
  rw [abs_mul, abs_of_nonneg (he i hi)]
  nlinarith [mul_le_mul_of_nonneg_right (ha i hi) (he i hi)]

theorem binary_split (x y w : ℝ) :
    2*((x-w/2)^2+(y-w/2)^2) = (x+y-w)^2+(x-y)^2 := by ring

theorem binary_signed (x y w : ℝ) :
    (x+y-w)^2 - (x-y)^2 = (2*x-w)*(2*y-w) := by ring

/-- A new digit contributes 1/b to the correction. If there are also
earlier nonconstant digits, their product coefficient a lies in [-1,1/2]. -/
theorem corrected_coefficient (a b : ℝ) (hb : 0 < b) (ha : -1 ≤ a)
    (hu : a ≤ 1/2) :
    1/(2*b) ≤ -a/b + 1/b ∧ -a/b + 1/b ≤ 2/b := by
  have hid : (1 : ℝ)/(2*b) = (1/2)/b := by field_simp
  rw [hid, ← add_div]
  constructor <;> exact div_le_div_of_nonneg_right (by linarith) hb.le

/-- An isolated nonconstant digit is removed exactly. -/
theorem corrected_single (b : ℝ) : -1/b + 1/b = 0 := by ring

/-- An upper bound for the corrected signed sum controls the parent
even when all the single-digit discrepancies are large. -/
theorem corrected_lower {ι : Type*} (S : Finset ι) (a c E : ι → ℝ)
    (v : ℝ) (h : ∀ i ∈ S, -c i ≤ a i) (he : ∀ i ∈ S, 0 ≤ E i) :
    v ≤ (v + ∑ i ∈ S, a i * E i) + ∑ i ∈ S, c i * E i := by
  rw [add_assoc, ← sum_add_distrib]
  apply le_add_of_nonneg_right
  apply sum_nonneg
  intro i hi
  rw [← add_mul]
  exact mul_nonneg (by linarith [h i hi]) (he i hi)

/-- An abstract profile may have nonzero mean discrepancy but zero
signed correlation at every power up to a fixed depth. -/
theorem hidden_bias (c : ℝ) (hc : 0 < c) :
    0 < ((1+c)+1-2)^2 ∧ ((1+c)+1-2)^2 - ((1+c)-1)^2 = 0 := by
  constructor
  · ring_nf
    positivity
  · ring

/-- If the parent approaches the supremum of all fixed residue
variances, both the signed and absolute upper limits approach it. -/
theorem squeeze (P M C A e : ℝ) (hp : M-e ≤ P)
    (hl : 2*P-M ≤ C) (hc : C ≤ A) (ha : A ≤ M) :
    |C-M| ≤ 2*e ∧ |A-M| ≤ 2*e := by
  constructor <;> rw [abs_le] <;> constructor <;> linarith

end
end BitstringSieve.Mixed.FixedPower
