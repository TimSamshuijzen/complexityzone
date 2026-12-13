import BitstringSieve.MixedScalarRatios

/-!
Finite steps of GAP_CHARACTER_MOMENT.md. The Fourier sheaves,
stratification estimates and passage to the limit are outside Lean.
-/
open Finset
namespace BitstringSieve.Mixed.GapCharacterMoment

/-- Parseval given the character orthogonality matrix.
The normalization by the group order is left outside. -/
theorem finite_energy {ι κ : Type*} [DecidableEq ι] (S : Finset ι) (T : Finset κ)
    (U : ι → ℝ) (C : κ → ι → ℂ)
    (ho : ∀ i ∈ S, ∀ j ∈ S, ∑ k ∈ T, C k i * star (C k j) =
      if i = j then (S.card : ℂ) else 0) :
    (∑ k ∈ T, (∑ i ∈ S, C k i * (U i : ℂ)) *
      star (∑ j ∈ S, C k j * (U j : ℂ))) =
      (S.card : ℂ) * ∑ i ∈ S, (U i : ℂ)^2 := by
  simp only [star_sum, star_mul, Complex.star_def, Complex.conj_ofReal, sum_mul_sum]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm]
  calc
    _ = ∑ j ∈ S, (if i = j then (S.card : ℂ) else 0) * (U i : ℂ) * U j := by
      refine sum_congr rfl fun j hj => ?_
      rw [← ho i hi j hj, Complex.star_def, sum_mul, sum_mul]
      refine sum_congr rfl fun k _ => ?_
      ring
    _ = _ := by simp [ite_mul, hi, sq, mul_assoc]

/-- Comparison of two distinct directions in the full rectangle average. -/
theorem two_origins {F : Type*} [Field F] (x y s t a b : F)
    (hs : s ≠ 0) (ht : t ≠ 0) (h : a ≠ b) :
    ((s*(x+a*y))/s - (t*(x+b*y))/t)/(a-b) = y := by
  rw [mul_div_cancel_left₀ _ hs, mul_div_cancel_left₀ _ ht]
  apply (div_eq_iff (sub_ne_zero.mpr h)).2
  ring

/-- The two side multipliers determine the second scale and direction. -/
theorem side_ratios {F : Type*} [Field F] (s t a b : F)
    (hs : s ≠ 0) (ht : t ≠ 0) (ha : a ≠ 0) :
    (t/s)*s = t ∧ (t*b/(s*a))/(t/s)*a = b := by
  constructor <;> field_simp
  ring

/-- Even Jordan blocks tensor to odd blocks in characteristic zero. -/
theorem block_parity (m n i : ℕ) (hi : i < min (2*m) (2*n)) :
    Odd (2*m+2*n-1-2*i) := by
  refine ⟨m+n-1-i, ?_⟩
  omega

/-- A common period of a three-factor additive phase. -/
theorem triangular_phase {F : Type*} [Field F] (s t b c u : F) :
    (-b*u)*s+(-c*u)*t+u*(b*s+c*t) = 0 := by ring

/-- Relative lower triangular change, in the coordinates of the first map. -/
theorem relative_map {F : Type*} [Field F] (m n a b c d e f : F)
    (ha : a ≠ 0) (hc : c ≠ 0) :
    d/a*(a*m) = d*m ∧
    ((e*c-f*b)/(a*c))*(a*m)+f/c*(b*m+c*n) = e*m+f*n := by
  constructor <;> field_simp <;> ring

/-- Coprimality with m is preserved when the last coefficient is a unit mod m. -/
theorem primitive_step (m n b c : ℕ) (hc : m.Coprime c) :
    m.Coprime (b*m+c*n) ↔ m.Coprime n := by
  rw [Nat.add_comm, Nat.mul_comm b, Nat.coprime_add_mul_left_right, Nat.coprime_mul_iff_right]
  exact and_iff_right hc

/-- A second representation with b in a full residue interval is unique. -/
theorem residue_unique (m c b d : ℕ) (hc : m.Coprime c) (hb : b < c) (hd : d < c)
    (h : b*m ≡ d*m [MOD c]) : b = d := by
  have he : b ≡ d [MOD c] := Nat.ModEq.cancel_right_of_coprime hc.symm h
  change b % c = d % c at he
  rwa [Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hd] at he

/-- The unwanted case in the prime multiplier trick is a common dilation. -/
theorem extra_pairs (a m k : ℕ) (h : a ∣ k) (hm : m.Coprime k) :
    Nat.gcd (a*m) k = a := by
  obtain ⟨l, rfl⟩ := h
  have he := (Nat.coprime_mul_iff_right.mp hm).2
  rw [Nat.gcd_mul_left, he.gcd_eq_one, mul_one]

/-- Second moment of a sum from its ordered correlations. -/
theorem gram_expansion {ι κ : Type*} (I : Finset ι) (S : Finset κ)
    (D : ι → κ → ℝ) :
    (∑ s ∈ S, (∑ i ∈ I, D i s)^2) =
      ∑ i ∈ I, ∑ j ∈ I, ∑ s ∈ S, D i s * D j s := by
  simp only [sq, sum_mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_comm

/-- Diagonal and off-diagonal costs for the triangular family. -/
theorem gram_rows {ι : Type*} [DecidableEq ι] (I : Finset ι) (G : ι → ι → ℝ)
    (B E : ℝ) (he : 0 ≤ E) (hd : ∀ i ∈ I, G i i ≤ B)
    (ho : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → G i j ≤ E) :
    (∑ i ∈ I, ∑ j ∈ I, G i j) ≤ I.card * (B + I.card * E) := by
  calc
    _ ≤ ∑ _i ∈ I, (B + I.card * E) := by
      refine sum_le_sum fun i hi => ?_
      rw [← add_sum_erase I _ hi]
      refine add_le_add (hd i hi) ?_
      calc
        _ ≤ ∑ _j ∈ I.erase i, E := sum_le_sum fun j hj =>
          ho i hi j (mem_erase.mp hj).2 (Ne.symm (mem_erase.mp hj).1)
        _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card (erase_subset i I)) he
    _ = _ := by rw [sum_const, nsmul_eq_mul]

/-- Cauchy with a mask for the pairs surviving the boundary cut. -/
theorem masked_sum {ι : Type*} (I : Finset ι) (a D : ι → ℝ) :
    (∑ i ∈ I, a i*D i)^2 ≤ (∑ i ∈ I, a i^2)*(∑ i ∈ I, D i^2) :=
  sum_mul_sq_le_sq_mul_sq I a D

/-- The saving from three parameters, a box smaller on two sides
and one average over moduli. -/
theorem amplification_cost (A : ℝ) (ha : 0 < A) :
    (1/A^2)*A^3/A^2 = 1/A ∧
    (A^2*(1/A^3)*A^2)/A^2 = 1/A := by
  constructor <;> field_simp <;> ring

end BitstringSieve.Mixed.GapCharacterMoment
