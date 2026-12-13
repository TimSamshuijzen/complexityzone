import BitstringSieve.MixedCrossingCells

/-!
Finite algebra in PRIVATE_ROW.md. The complete trace estimates and the
arithmetic averages over directions and denominators are outside Lean.
-/
open Finset
namespace BitstringSieve.Mixed.PrivateRow

/-- Two injections into the line colors have exactly the desired overlap. -/
theorem one_common {α β : Type*} (color : α → β) (a b c d e : α)
    (h : ∀ i ∈ ({a,b,c} : Set α), ∀ j ∈ ({b,d,e} : Set α),
      color i = color j → i = b ∧ j = b) :
    ({a,b,c} : Set α) ∩ {b,d,e} = {b} := by
  ext i
  constructor
  · intro hi
    exact (h i hi.1 i hi.2 rfl).1
  · intro hi
    have e : i = b := hi
    subst i
    simp

/-- After coloring, the two unshared factors can be taken out of the row sum. -/
theorem factor {ι α β : Type*} (I : Finset ι) (S : Finset α) (T : Finset β)
    (p q : ι → ℝ) (u : α → ℝ) (v : β → ℝ) :
    (∑ i ∈ I, ∑ a ∈ S, ∑ b ∈ T, (p i * u a) * (q i * v b)) =
      (∑ i ∈ I, p i*q i) * (∑ a ∈ S, u a) * ∑ b ∈ T, v b := by
  rw [sum_mul, sum_mul]
  simp only [mul_sum, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
  ring

/-- Stripping off the common factors leaves a row Gram entry. -/
theorem strip {ι : Type*} (I : Finset ι) (a b : ℝ) (u v : ι → ℝ) :
    (∑ i ∈ I, a*b*u i*v i) = a*b * ∑ i ∈ I, u i*v i := by
  simp only [mul_sum, mul_assoc]

/-- Fourth powers of row inner products are controlled by a sixth trace
through a separate diagonal bound. -/
theorem diagonal {ι : Type*} (I : Finset ι) (u v : ι → ℝ)
    (D : ℝ) (h : ∑ i ∈ I, u i^2 ≤ D) :
    (∑ i ∈ I, u i*v i)^2 ≤ D * ∑ i ∈ I, v i^2 :=
  (sum_mul_sq_le_sq_mul_sq I u v).trans (mul_le_mul_of_nonneg_right h (by positivity))

/-- The averaged square of a row inner product is a pairing of two Gram matrices. -/
theorem exchange {ι α β : Type*} (I : Finset ι) (S : Finset α) (T : Finset β)
    (p : α → ι → ℝ) (q : β → ι → ℝ) :
    (∑ a ∈ S, ∑ b ∈ T, (∑ i ∈ I, p a i * q b i)^2) =
      ∑ i ∈ I, ∑ j ∈ I, (∑ a ∈ S, p a i * p a j) * ∑ b ∈ T, q b i * q b j := by
  have sqe (a : α) (b : β) :
      (∑ i ∈ I, p a i * q b i)^2 =
       ∑ i ∈ I, ∑ j ∈ I, (p a i * p a j) * (q b i * q b j) := by
    rw [sq, sum_mul]
    simp only [mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    ring
  simp_rw [sqe]
  rw [sum_comm (s := S) (t := T)]
  simp_rw [sum_comm (s := S) (t := I)]
  rw [sum_comm (s := T) (t := I)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm (s := T) (t := I)]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => (sum_mul ..).symm

/-- Summing a squared mix of row inner products against the other Gram matrix. -/
theorem off_diagonal {ι : Type*} (I : Finset ι) (w d : ι → ℝ) :
    (∑ i ∈ I, w i^2 * d i)^2 ≤ (∑ i ∈ I, w i^4) * ∑ i ∈ I, d i^2 := by
  have e (x : ℝ) : (x^2)^2 = x^4 := by ring
  apply (sum_mul_sq_le_sq_mul_sq I (fun i => w i^2) d).trans
  exact le_of_eq (congrArg (fun z : ℝ => z * ∑ i ∈ I, d i^2)
    (sum_congr rfl fun i _ => e (w i)))

/-- The product of restricted squared row lengths sums to a square. -/
theorem lengths {ι : Type*} (I : Finset ι) (d : ι → ℝ) :
    (∑ i ∈ I, ∑ j ∈ I, (d i * d j)^2) = (∑ i ∈ I, d i^2)^2 := by
  rw [sq (∑ i ∈ I, d i^2), sum_mul]
  simp only [mul_pow, mul_sum]

/-- Local weighted Cauchy with a cutoff on the sample energy. -/
theorem energy_cut {ι : Type*} (I : Finset ι) (w q b : ι → ℝ) (T : ℝ) (ht : 0 ≤ T)
    (hw : ∀ i ∈ I, 0 ≤ w i) (hb : ∀ i ∈ I, 0 ≤ b i) :
    (∑ i ∈ I, w i * (q i * (if b i ≤ T then b i else 0)))^2 ≤
      (∑ i ∈ I, w i * (q i)^2) * (T * ∑ i ∈ I, w i * b i) := by
  apply (DirectionLags.weighted I w q (fun i => if b i ≤ T then b i else 0) hw).trans
  apply mul_le_mul_of_nonneg_left _ (sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _))
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (hw i hi)
  split
  · next h => rw [sq]; exact mul_le_mul_of_nonneg_right h (hb i hi)
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact mul_nonneg ht (hb i hi)

/-- Exponents for the cycle moment, the covariance and the cutoff. -/
theorem exponents :
    (6:ℚ) * 4/5 + 6 = 54/5 ∧
    (2:ℚ) - 8 + 54/5 - 4 = 4/5 ∧
    -(1:ℚ) + (4/5)/2 = -3/5 ∧
    (-(3:ℚ)/5 + 1/2)/2 = -1/20 ∧
    (-(3:ℚ)/5 + 4/5)/2 = 1/10 ∧
    -(1:ℚ)/2 + 3/4*(3/5) = -1/20 ∧
    -(1:ℚ)/2 + 3/4*(2/3) = 0 := by
  norm_num

end BitstringSieve.Mixed.PrivateRow
