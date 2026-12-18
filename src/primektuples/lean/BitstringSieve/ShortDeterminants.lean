import BitstringSieve.AnchoredCompletions
import Mathlib.Data.ZMod.Basic

/-!
See SHORT_DETERMINANTS.md. The analytic estimates on the primes and
the sieving argument are in the note. Here we verify finite parts of
the determinant calculation and the transfer of a variance estimate.
-/

open Finset
namespace BitstringSieve.ShortDeterminants
noncomputable section

/-- At three, a nonzero product avoiding the residue 2 must equal 1. -/
theorem admissible_three : ∀ t : ZMod 3, t ≠ 0 → t ≠ 2 → t = 1 := by decide

/-- Necessary for the two exact factorizations when p' = p + 2 b h. -/
theorem gap_at_three {p q m b h : ZMod 3}
    (hm : m ≠ 0) (hb : b ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0)
    (hu : m*p ≠ 2) (hv : m*q ≠ 2) (he : q = p+2*b*h) : h = 0 := by
  have ha := admissible_three _ (mul_ne_zero hm hp) hu
  have hd := admissible_three _ (mul_ne_zero hm hq) hv
  have heq : q = p := mul_left_cancel₀ hm (hd.trans ha.symm)
  rw [heq] at he
  have hz : 2*b*h = 0 := by linear_combination -he
  exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (by decide) hb)

/-- For residual divisibility tests at large primes, the same
nonintersection applies to the two modulus labels. -/
theorem disjoint_tests {u v d e : ℕ} (h : u.Coprime v)
    (hd : d ∣ u) (he : e ∣ v) : d.Coprime e :=
  (Nat.Coprime.of_dvd_left hd h).of_dvd_right he

/-- At a prime not dividing b, an equal gap residue gives the
same forbidden class of m. Otherwise the classes differ. -/
theorem coincident_roots {F : Type*} [Field F] {m b p h : F}
    (ht : (2 : F) ≠ 0) (hb : b ≠ 0) (hp : m*p = 2) :
    m*(p+2*b*h) = 2 ↔ h = 0 := by
  constructor
  · intro hq
    have hm : m ≠ 0 := by
      intro hz
      rw [hz, zero_mul] at hp
      exact ht hp.symm
    have he : m*(2*b*h) = 0 := by linear_combination hq - hp
    exact (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hm)).resolve_left
      (mul_ne_zero ht hb)
  · rintro rfl
    simpa using hp

/-- Prime-pair factor times the two-residual factor when the
local prime divides h. -/
theorem local_same {r : ℝ} (hr : 2 < r) :
    (r/(r-1))*((r-1)/(r-2)) = r/(r-2) := by
  have h : r-1 ≠ 0 := by linarith
  field_simp

theorem local_different {r : ℝ} (hr : 2 < r) :
    (r*(r-2)/(r-1)^2) * ((r-1)*(r-3)/(r-2)^2) =
      r*(r-3)/((r-1)*(r-2)) := by
  have h₁ : r-1 ≠ 0 := by linarith
  have h₂ : r-2 ≠ 0 := by linarith
  field_simp
  ring

theorem local_average {r : ℝ} (hr : 2 < r) :
    (r/(r-2) + (r-1)*(r*(r-3)/((r-1)*(r-2)))) / r = 1 := by
  have h₁ : r-1 ≠ 0 := by linarith
  have h₂ : r-2 ≠ 0 := by linarith
  have h₃ : r ≠ 0 := by linarith
  field_simp
  ring

/-- At the other residues the small loss is summable. -/
theorem local_loss {r : ℝ} (hr : 2 < r) :
    r*(r-3)/((r-1)*(r-2)) = 1-2/((r-1)*(r-2)) := by
  have h₁ : r-1 ≠ 0 := by linarith
  have h₂ : r-2 ≠ 0 := by linarith
  field_simp
  ring

/-- Including the zero gap makes the triangular average exactly
one per residue when K is a multiple of the modulus. -/
theorem triangular_multiples (q n : ℕ) :
    (∑ j ∈ range n, (q*n - q*j : ℤ)) * 2 - (q*n : ℤ) =
      (q : ℤ)*n^2 := by
  simp only [← mul_sub, ← mul_sum]
  have hs : (∑ i ∈ range n, (i : ℤ))*2 = (n:ℤ)*(n-1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, Nat.cast_succ]
      nlinarith
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
  linear_combination -(q : ℤ) * hs

/-- A nonnegative majorant of the quotient set transfers a
mean-square estimate even when the genuine quotient is rare. -/
theorem transfer_variance {α : Type*} (S T : Finset α) (h : S ⊆ T)
    (B Z : α → ℝ) (C : ℝ) (hn : ∀ i ∈ T, 0 ≤ B i)
    (hb : ∀ i ∈ S, 1 ≤ B i) :
    ∑ i ∈ S, (Z i-C)^2 ≤ ∑ i ∈ T, B i*(Z i-C)^2 := by
  calc
    _ ≤ ∑ i ∈ S, B i*(Z i-C)^2 := sum_le_sum fun i hi =>
      le_mul_of_one_le_left (sq_nonneg _) (hb i hi)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg h fun i hi _ =>
      mul_nonneg (hn i hi) (sq_nonneg _)

/-- Moments in the enlarged quotient set. -/
theorem variance_expansion {α : Type*} (S : Finset α) (B Z : α → ℝ) (C : ℝ) :
    ∑ i ∈ S, B i*(Z i-C)^2 =
      (∑ i ∈ S, B i*Z i^2) - 2*C*(∑ i ∈ S, B i*Z i) + C^2*∑ i ∈ S, B i := by
  rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

/-- F represents the genuine normalized window sums, or any
signed selection dominated by them. Z is the comparison. -/
theorem mixed_windows {α : Type*} (S : Finset α) (F Z : α → ℝ) (C : ℝ) :
    ((∑ i ∈ S, F i*Z i) - C*(∑ i ∈ S, F i))^2 ≤
      (∑ i ∈ S, F i^2)*(∑ i ∈ S, (Z i-C)^2) := by
  rw [mul_sum, ← sum_sub_distrib]
  have he : (∑ i ∈ S, (F i*Z i-C*F i)) = ∑ i ∈ S, F i*(Z i-C) :=
    sum_congr rfl fun _ _ => by ring
  rw [he]
  exact sum_mul_sq_le_sq_mul_sq S F (fun i => Z i-C)

/-- Erasing the diagonal when one entry is uniformly small. -/
theorem mixed_diagonal {α : Type*} (S : Finset α) (F Z : α → ℝ)
    {δ : ℝ} (hz : ∀ i ∈ S, |Z i| ≤ δ) :
    |∑ i ∈ S, F i*Z i| ≤ δ * ∑ i ∈ S, |F i| := by
  rw [mul_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i hi => ?_)
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hz i hi) (abs_nonneg _)

/-- The ordered off-diagonal form, with both orders present. -/
def pairs {α : Type*} (S : Finset α) (k : α → α → ℝ) (F G : α → ℝ) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ S, k i j * F i * G j

theorem swap_pairs {α : Type*} (S : Finset α) (k : α → α → ℝ)
    (F G : α → ℝ) (h : ∀ i j, k i j = k j i) :
    pairs S k F G = pairs S k G F := by
  unfold pairs
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [h j i]
  ring

theorem subtract_comparison {α : Type*} (S : Finset α) (k : α → α → ℝ)
    (F G : α → ℝ) (h : ∀ i j, k i j = k j i) :
    pairs S k (F-G) (F-G) =
      pairs S k F F - 2*pairs S k F G + pairs S k G G := by
  have he : pairs S k (F-G) (F-G) =
      pairs S k F F - pairs S k F G - pairs S k G F + pairs S k G G := by
    unfold pairs
    simp only [← sum_sub_distrib, ← sum_add_distrib, Pi.sub_apply]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [he, swap_pairs S k G F h]
  ring

/-- The gap to the target survives taking a subsequential limit.
Q is the signed off-diagonal sum after subtracting the comparison. -/
theorem centered_threshold {H J Q : ℝ} (hw : H^2 ≤ 165/100000*H + J)
    (he : Q = J - 44/100*H + (22/100)^2)
    (hq : Q ≤ 829/100000) :
    H < 31388/100000 ∧ J < 98/1000 := by
  have hh : H < 31388/100000 := by
    by_contra! h
    nlinarith [sq_nonneg (H - 31388/100000)]
  exact ⟨hh, by linarith⟩

end
end BitstringSieve.ShortDeterminants
