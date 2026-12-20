import Multisets.Smooth
import Mathlib.NumberTheory.EulerProduct.Basic

/-!
# The reciprocals of a row

A row holds infinitely many numbers: the prime of the row times any product
of primes up to it. Their reciprocals add up to a finite product over the
primes of the rows in front, Euler's product cut off at the row. The
reciprocals of row one add up to 1, those of row two also to 1, and those of
row three to 3/4.
-/

namespace Multisets

variable {r n : ℕ}

/-- The numbers of row `r`, in all columns. -/
def row (r : ℕ) : Set ℕ := {n | ∃ k, InCell r k n}

/-- A row holds its prime times the numbers without a prime factor above it. -/
theorem mem_row_iff (hr : 1 ≤ r) :
    n ∈ row r ↔ ∃ m ∈ (rowPrime r + 1).smoothNumbers, n = rowPrime r * m := by
  have hp := rowPrime_prime hr
  constructor
  · rintro ⟨k, h⟩
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by have := h.col_pos; omega⟩
    obtain ⟨-, x, hx, rfl⟩ := cell_product.mp h
    obtain ⟨h0, -, hb⟩ := primeProduct_iff.mp hx
    exact ⟨x, Nat.mem_smoothNumbers.mpr ⟨h0, fun q hq => Nat.lt_succ_of_le (hb q hq)⟩, rfl⟩
  · rintro ⟨m, hm, rfl⟩
    obtain ⟨h0, hb⟩ := Nat.mem_smoothNumbers.mp hm
    exact ⟨m.primeFactorsList.length + 1, cell_product.mpr ⟨hp, m,
      primeProduct_iff.mpr ⟨h0, rfl, fun q hq => Nat.lt_succ_iff.mp (hb q hq)⟩, rfl⟩⟩

/-- The primes up to the prime of row `r` are the primes of the rows up to `r`. -/
theorem primesBelow_rowPrime (r : ℕ) :
    (rowPrime r + 1).primesBelow = (Finset.range r).image (fun i => rowPrime (i + 1)) := by
  ext q
  simp only [Nat.mem_primesBelow, Finset.mem_image, Finset.mem_range, Nat.lt_succ_iff]
  constructor
  · rintro ⟨hle, hq⟩
    obtain ⟨j, hj, rfl⟩ := exists_row hq
    have hjr : j ≤ r := rowPrime_strictMono.le_iff_le.mp hle
    exact ⟨j - 1, by omega, by rw [Nat.sub_add_cancel hj]⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨rowPrime_mono (by omega), rowPrime_prime (by omega)⟩

/-- The reciprocal, as a map that respects products. -/
noncomputable def invHom : ℕ →* ℝ where
  toFun n := (n : ℝ)⁻¹
  map_one' := by simp
  map_mul' a b := by rw [Nat.cast_mul, mul_inv]

theorem invHom_apply (n : ℕ) : invHom n = (n : ℝ)⁻¹ := rfl

theorem norm_invHom_lt_one {q : ℕ} (hq : q.Prime) : ‖invHom q‖ < 1 := by
  have h1 : (1 : ℝ) < q := by exact_mod_cast hq.one_lt
  rw [invHom_apply, norm_inv, Real.norm_natCast]
  exact inv_lt_one_of_one_lt₀ h1

/-- The reciprocals of a row add up to the reciprocal of its prime times Euler's
product over the primes up to it. -/
theorem hasSum_row (hr : 1 ≤ r) :
    HasSum (fun n : row r => ((n : ℕ) : ℝ)⁻¹)
      ((rowPrime r : ℝ)⁻¹ * ∏ i ∈ Finset.range r, (1 - (rowPrime (i + 1) : ℝ)⁻¹)⁻¹) := by
  have hp := rowPrime_prime hr
  have H := ((EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
    (f := invHom) (fun hq => norm_invHom_lt_one hq) (rowPrime r + 1)).2).mul_left
      ((rowPrime r : ℝ)⁻¹)
  rw [primesBelow_rowPrime,
    Finset.prod_image (fun i _ j _ h => by simpa using rowPrime_injective h)] at H
  let e : (rowPrime r + 1).smoothNumbers → row r :=
    fun m => ⟨rowPrime r * m, (mem_row_iff hr).mpr ⟨m, m.2, rfl⟩⟩
  have he : Function.Bijective e := by
    constructor
    · intro a b hab
      exact Subtype.ext (Nat.eq_of_mul_eq_mul_left hp.pos (congrArg Subtype.val hab))
    · rintro ⟨n, hn⟩
      obtain ⟨m, hm, rfl⟩ := (mem_row_iff hr).mp hn
      exact ⟨⟨m, hm⟩, rfl⟩
  have hfun : (fun n : row r => ((n : ℕ) : ℝ)⁻¹) ∘ ⇑(Equiv.ofBijective e he) =
      fun m : (rowPrime r + 1).smoothNumbers => (rowPrime r : ℝ)⁻¹ * invHom m := by
    funext m
    show ((rowPrime r * (m : ℕ) : ℕ) : ℝ)⁻¹ = (rowPrime r : ℝ)⁻¹ * ((m : ℕ) : ℝ)⁻¹
    rw [Nat.cast_mul, mul_inv]
  rw [← Equiv.hasSum_iff (Equiv.ofBijective e he), hfun]
  exact H

/-- The same sum, with the factor of the row itself worked out. -/
theorem hasSum_row_succ (r : ℕ) :
    HasSum (fun n : row (r + 1) => ((n : ℕ) : ℝ)⁻¹)
      (((rowPrime (r + 1) : ℝ) - 1)⁻¹ *
        ∏ i ∈ Finset.range r, (1 - (rowPrime (i + 1) : ℝ)⁻¹)⁻¹) := by
  have h := hasSum_row (r := r + 1) (by omega)
  have hp0 : (rowPrime (r + 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (rowPrime_prime (by omega)).ne_zero
  have he : (rowPrime (r + 1) : ℝ)⁻¹ * (1 - (rowPrime (r + 1) : ℝ)⁻¹)⁻¹ =
      ((rowPrime (r + 1) : ℝ) - 1)⁻¹ := by
    rw [← mul_inv, mul_sub, mul_one, mul_inv_cancel₀ hp0]
  rw [Finset.prod_range_succ, mul_left_comm, mul_comm, he] at h
  exact h

/-- The reciprocals of row one add up to 1. -/
theorem hasSum_row_one : HasSum (fun n : row 1 => ((n : ℕ) : ℝ)⁻¹) 1 := by
  convert hasSum_row_succ 0 using 1
  norm_num

/-- The reciprocals of row two add up to 1. -/
theorem hasSum_row_two : HasSum (fun n : row 2 => ((n : ℕ) : ℝ)⁻¹) 1 := by
  convert hasSum_row_succ 1 using 1
  norm_num

/-- The reciprocals of row three add up to 3/4. -/
theorem hasSum_row_three : HasSum (fun n : row 3 => ((n : ℕ) : ℝ)⁻¹) (3 / 4) := by
  convert hasSum_row_succ 2 using 1
  norm_num [Finset.prod_range_succ]

end Multisets
