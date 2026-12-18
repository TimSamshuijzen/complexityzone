import BitstringSieve.ForcedPrime

/-!
Character pairing at shift two. See GAUSS_PAIR.md for the hybrid
mean values and their application to the exact prime products.
-/
open Finset
open scoped ComplexConjugate

namespace BitstringSieve.GaussPair

/-- The diagonal identity for one packet of lifted characters.
It applies separately at each additive frequency offset. -/
theorem energy {ι α : Type*} (I : Finset ι) (A : Finset α)
    (x : ι → ℂ) (f : ι → α → ℂ) [DecidableEq ι] (w : ℝ)
    (ho : ∀ i ∈ I, ∀ j ∈ I, (∑ a ∈ A, f i a * conj (f j a)) =
      if i = j then (w : ℂ) else 0) :
    (∑ a ∈ A, ‖∑ i ∈ I, x i * f i a‖^2) = w * ∑ i ∈ I, ‖x i‖^2 := by
  apply Complex.ofReal_injective
  have he := ForcedPrime.expansion I I A x (fun i => conj (x i)) f
    (fun i a => conj (f i a)) (fun _ => 1)
  simp only [one_mul] at he
  rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_sum]
  have hc : ∀ z : ℂ, ((‖z‖^2 : ℝ) : ℂ) = z * conj z := by
    intro z
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [hc, map_sum, map_mul]
  rw [he, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_eq_single_of_mem i hi]
  · rw [ho i hi i hi, if_pos rfl]
    ring
  · intro j hj hji
    rw [ho i hi j hj, if_neg (Ne.symm hji), mul_zero]

/-- A phase of modulus one preserves the square norm. -/
theorem phase_energy {α : Type*} (A : Finset α) (phase F : α → ℂ)
    (hp : ∀ a ∈ A, ‖phase a‖ = 1) :
    ∑ a ∈ A, ‖phase a * F a‖^2 = ∑ a ∈ A, ‖F a‖^2 := by
  refine sum_congr rfl fun a ha => ?_
  rw [norm_mul, hp a ha, one_mul]

/-- Operator norm estimate for a complete shifted pairing, with
no loss for the number of characters. -/
theorem paired_square {α : Type*} (A : Finset α) (phase F T : α → ℂ)
    (hp : ∀ a ∈ A, ‖phase a‖ = 1) :
    ‖∑ a ∈ A, phase a * F a * conj (T a)‖^2 ≤
      (∑ a ∈ A, ‖F a‖^2) * (∑ a ∈ A, ‖T a‖^2) := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le A
    (fun a => phase a * F a * conj (T a))) 2
  simp only [norm_mul, RCLike.norm_conj] at h
  refine le_trans h (ForcedPrime.pair_square A (fun a => ‖phase a‖ * ‖F a‖)
    (fun a => ‖T a‖) ?_ le_rfl)
  exact sum_le_sum fun a ha => by simp [hp a ha]

/-- Keep the phase z^(2*a) through both expansions. -/
theorem fixed_pair {ι κ : Type*} (I : Finset ι) (J : Finset κ)
    (A : Finset ℕ) (x : ι → ℂ) (y : κ → ℂ)
    (f : ι → ℕ → ℂ) (g : κ → ℕ → ℂ) (z : ℂ) :
    (∑ a ∈ A, z^(2*a) * (∑ i ∈ I, x i * f i a) *
      conj (∑ j ∈ J, y j * g j a)) =
    ∑ i ∈ I, ∑ j ∈ J, x i * conj (y j) *
      ∑ a ∈ A, z^(2*a) * f i a * conj (g j a) := by
  simp only [map_sum, map_mul]
  exact ForcedPrime.expansion I J A x (fun j => conj (y j)) f
    (fun j a => conj (g j a)) (fun a => z^(2*a))

/-- The arguments are 13th roots of the normalized coefficient
norms. Thus powers 24 and 26 represent moments 24/13 and 2. -/
theorem small_energy {ι : Type*} (I : Finset ι) (b : ι → ℝ)
    (hb : ∀ i ∈ I, 0 ≤ b i) (t : ℝ) :
    (∑ i ∈ I.filter (fun i => b i ≤ t), (b i ^ 13)^2) ≤
      t^2 * ∑ i ∈ I, b i ^ 24 := by
  let S := I.filter fun i => b i ≤ t
  calc (∑ i ∈ S, (b i ^ 13)^2) ≤ ∑ i ∈ S, t^2 * b i^24 := by
         refine sum_le_sum fun i hi => ?_
         obtain ⟨hi', h⟩ := mem_filter.mp hi
         rw [show (b i ^ 13)^2 = b i^2*b i^24 by ring]
         exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hb i hi') h 2) (by positivity)
       _ ≤ ∑ i ∈ I, t^2 * b i^24 :=
         sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => by positivity
       _ = _ := (mul_sum ..).symm

theorem large_mass {ι : Type*} (I : Finset ι) (b : ι → ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    t^11 * (∑ i ∈ I.filter (fun i => t < b i), b i^13) ≤
      ∑ i ∈ I, b i ^ 24 := by
  rw [mul_sum]
  refine le_trans (b := ∑ i ∈ I.filter (fun i => t < b i), b i^24)
    (sum_le_sum fun i hi => ?_) ?_
  · have h := (mem_filter.mp hi).2
    have hu := le_trans ht h.le
    rw [show b i ^ 24 = b i ^ 11 * b i ^ 13 by ring]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht h.le 11) (by positivity)
  · exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => by positivity

/-- After the unit character sum and normalization of the coefficient,
the square weight costs only 1/(g*v). -/
theorem weight {g v k d X : ℝ} (hg : 0 < g) (hv : 0 < v) (hk : 0 < k)
    (he : d = g*k*v) :
    d * (k / (k*v)^2) * (X / g^2) = X/(g*v) := by
  rw [he]
  field_simp
  ring

/-- The amount of hybrid large sieve length needed for a prime
power polynomial after removing a divisor of exponent G. -/
theorem hybrid_range {u v G W : ℝ} (hu : u ≤ v) (hv : v ≤ 445/1000)
    (hw : 0 ≤ W) :
    2*(u-G-W)+(v-u) ≤ 890/1000 - 2*G := by linarith

theorem full_powers {P Q J F : ℝ} (hp : 205/1000 ≤ P) (hq : 23/100 ≤ Q)
    (hj : 25/100 ≤ J) (hf : 294/1000 ≤ F) :
    890/1000 ≤ 2*(P+J) ∧ 890/1000 ≤ 4*Q ∧ 882/1000 ≤ 3*F := by
  refine ⟨?_,?_,?_⟩ <;> linarith

theorem one_removed {G A B C : ℝ} (hg : 205/1000 ≤ G)
    (ha : 205/1000 ≤ A) (hb : 205/1000 ≤ B) (hc : 25/100 ≤ C) :
    890/1000 - 2*G ≤ 3*A ∧ 890/1000 - 2*G ≤ 3*B ∧
    890/1000 - 2*G ≤ 2*C := by
  refine ⟨?_,?_,?_⟩ <;> linarith

theorem two_removed {G A B : ℝ} (hg : 435/1000 ≤ G)
    (ha : 205/1000 ≤ A) (hb : 205/1000 ≤ B) :
    890/1000 - 2*G ≤ A ∧ 890/1000 - 2*G ≤ B := by
  constructor <;> linarith

theorem left_cubes {A u v : ℝ} (ha : 1929/10000 ≤ A)
    (hu : u ≤ 1/10) (hv : v ≤ 445/1000) :
    u+v ≤ 3*A ∧ u < A := by
  constructor <;> linarith

theorem reciprocal_sums :
    (1:ℚ)/2+1/4+1/3 = 13/12 ∧
    (13:ℚ)/12 ≤ 1/3+1/3+1/2 ∧
    (13:ℚ)/12 ≤ 1+1 ∧ (13:ℚ)/12 ≤ 4/3 ∧
    (24:ℚ)/13 * (13/12) = 2 := by norm_num

/-- Single modulus and averaged losses for the ab group and
its complementary factor. -/
theorem left_losses {m u v : ℝ} (hm : 404/1000 ≤ m) (hm' : m ≤ 406/1000)
    (hu : 1/10 ≤ u) (hu' : u ≤ v) (hv : v ≤ 445/1000) :
    max 0 (v-m) + max 0 (v-(1-m)) +
      max 0 (u+v-m) + max 0 (u+v-(1-m)) ≤ 1845/1000*u := by
  rw [max_eq_left (show v-(1-m) ≤ 0 by linarith),
    max_def 0 (v-m), max_def 0 (u+v-m), max_def 0 (u+v-(1-m))]
  split_ifs <;> linarith

/-- Only the cube of f can fall short. Its hybrid moment has
weight 4/13. The norm cutoff is D^(-1/27). -/
theorem savings {u v : ℝ} (hu : 0 ≤ u) (hu' : u ≤ v) (hv : v ≤ 445/1000) :
    4/13 * max 0 (u+v-882/1000) - (2-24/13)*u/27 ≤ -u/6500 ∧
    4/13 * max 0 (u+v-882/1000) + (24/13-1)*u/27 ≤ 37/1000*u := by
  rw [max_def]
  split_ifs <;> constructor <;> linarith

/-- After pairing with the Gauss sum even the longer side saves
a power, including both the single and averaged losses. -/
theorem large_gain {u v m : ℝ} (hm : 404/1000 ≤ m) (hm' : m ≤ 406/1000)
    (hu : 1/10 ≤ u) (hu' : u ≤ v) (hv : v ≤ 445/1000) :
    -u/2 + 37/1000*u + (max 0 (v-m) + max 0 (v-(1-m)) +
      max 0 (u+v-m) + max 0 (u+v-(1-m)))/4 ≤ -u/600 := by
  linarith [left_losses hm hm' hu hu' hv]

theorem complement_exponent {u v η : ℝ} (hv : v = 445/1000 - η)
    (hη : 0 ≤ η) (hu : v ≤ u) (hu' : u ≤ 1-v) {m : ℝ}
    (hm : 48/100 ≤ m) (hm' : m ≤ 1/2) :
    -u ≤ -v ∧ -m ≤ -v ∧ -(1-m) ≤ -v ∧ u-1 ≤ -v ∧
    1-v = 555/1000+η := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith

end BitstringSieve.GaussPair
