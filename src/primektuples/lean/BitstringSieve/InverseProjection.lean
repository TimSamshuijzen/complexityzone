import BitstringSieve.CorrelationFlow
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
Finite part of INVERSE_PROJECTION.md.  S consists of the odd preceding
primes, K of the ones whose actual residues are retained. The analytic
estimates for sums over anchors are outside this module.
-/

open Finset
namespace BitstringSieve.InverseProjection
noncomputable section

def density (q : ℕ) : ℝ := ((q : ℝ) - 2) / ((q : ℝ) - 1)

def mean (S : Finset ℕ) : ℝ := ∏ q ∈ S, density q

/-- For cofactor r and signed gap t, exactly one unit multiplier v
makes the neighbor r - t*v vanish. -/
theorem local_mean (q : ℕ) [Fact q.Prime] (r t : (ZMod q)ˣ) :
    (∑ v : (ZMod q)ˣ, if r = t * v then (0 : ℝ) else 1) /
      (Fintype.card (ZMod q)ˣ : ℝ) = density q := by
  classical
  have eq (v : (ZMod q)ˣ) :
      (if r = t * v then (0 : ℝ) else 1) =
        1 - (if v = t⁻¹ * r then 1 else 0) := by
    have e : r = t * v ↔ v = t⁻¹ * r := by
      rw [eq_inv_mul_iff_mul_eq, eq_comm]
    simp only [e]
    split <;> norm_num
  have hq : 1 ≤ q := (Fact.out : q.Prime).one_lt.le
  simp only [eq, sum_sub_distrib, sum_ite_eq', mem_univ, if_true, sum_const,
    card_univ, nsmul_eq_mul, mul_one, ZMod.card_units, Nat.cast_sub hq,
    Nat.cast_one, density]
  ring

def pass (m q : ℕ) : ℝ := if q ∣ m then 0 else 1

def centered (m q : ℕ) : ℝ :=
  (1 - ((q : ℝ) - 1) * (1 - pass m q)) / ((q : ℝ) - 2)

theorem local_factor (m q : ℕ) (hq : 2 < q) :
    density q * (1 + centered m q) = pass m q := by
  have h : (2 : ℝ) < q := by exact_mod_cast hq
  unfold density centered
  field_simp [show (q : ℝ) - 1 ≠ 0 by linarith, show (q : ℝ) - 2 ≠ 0 by linarith]
  ring

/-- Count a pass on the retained primes, with independent unit means
on the omitted ones. -/
def projected (S K : Finset ℕ) (m : ℕ) : ℝ :=
  mean (S \ K) * ∏ q ∈ K, pass m q

theorem expansion {S K : Finset ℕ} (hK : K ⊆ S) (ho : ∀ q ∈ S, 2 < q) (m : ℕ) :
    projected S K m =
      mean S * ∑ D ∈ K.powerset, ∏ q ∈ D, centered m q := by
  unfold projected mean
  rw [← prod_one_add, ← prod_sdiff hK, mul_assoc, ← prod_mul_distrib]
  exact congrArg _ (prod_congr rfl fun q hq => (local_factor m q (ho q (hK hq))).symm)

theorem omitted {S K : Finset ℕ} (hK : K ⊆ S) (ho : ∀ q ∈ S, 2 < q) (m : ℕ) :
    (∏ q ∈ S, pass m q) - projected S K m =
      mean S * ∑ D ∈ S.powerset \ K.powerset, ∏ q ∈ D, centered m q := by
  have h := expansion (Subset.refl S) ho m
  have he : projected S S m = ∏ q ∈ S, pass m q := by simp [projected, mean]
  rw [he] at h
  rw [h, expansion hK ho, ← mul_sub, sum_sdiff_eq_sub (powerset_mono.mpr hK)]

/-- The extra cut in the sum over p is exactly max D < p. -/
theorem support {D : Finset ℕ} {p Y : ℕ} (hD : D.Nonempty) :
    let S := (Ioo 2 p).filter Nat.Prime
    D ∈ S.powerset \ (S.filter (· ≤ Y)).powerset ↔
      (∀ q ∈ D, Nat.Prime q ∧ 2 < q) ∧ Y < D.max' hD ∧ D.max' hD < p := by
  dsimp only
  rw [mem_sdiff, mem_powerset, mem_powerset]
  have hm := max'_mem D hD
  constructor
  · rintro ⟨h, hn⟩
    refine ⟨fun q hq => ⟨(mem_filter.mp (h hq)).2,
      (mem_Ioo.mp (mem_filter.mp (h hq)).1).1⟩, ?_,
      (mem_Ioo.mp (mem_filter.mp (h hm)).1).2⟩
    by_contra! hle
    exact hn fun q hq => mem_filter.mpr ⟨h hq, (le_max' D q hq).trans hle⟩
  · rintro ⟨h, hy, hp⟩
    exact ⟨fun q hq => mem_filter.mpr ⟨mem_Ioo.mpr ⟨(h q hq).2,
      (le_max' D q hq).trans_lt hp⟩, (h q hq).1⟩,
      fun hn => (not_le_of_gt hy) (mem_filter.mp (hn hm)).2⟩

open scoped Classical in
/-- The principal character is absent at each selected prime. -/
theorem nonprincipal (q : ℕ) [Fact q.Prime] (m : ℕ) (a b : ZMod q)
    (ha : IsUnit a) (hb : IsUnit b) (hit : q ∣ m ↔ a = b) :
    (centered m q : ℂ) =
      -(∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1,
        χ a⁻¹ * χ b) / ((q : ℂ) - 2) := by
  have hq : 1 ≤ q := (Fact.out : q.Prime).one_lt.le
  rw [sum_erase_eq_sub (mem_univ _), DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha,
    Nat.totient_prime (Fact.out : q.Prime), Nat.cast_sub hq,
    MulChar.one_apply ha.inv, MulChar.one_apply hb]
  unfold centered pass
  by_cases h : a = b
  · rw [if_pos (hit.mpr h), if_pos h]
    push_cast
    ring
  · rw [if_neg (mt hit.mp h), if_neg h]
    push_cast
    ring

/-- Both least factors are above the retained cutoff. If they are
distinct and both active, the two orientations give only one loss. -/
theorem two_active {p q : ℕ} (hne : p ≠ q) (w : ℕ → ℝ) :
    ((if p ≤ q then (1 : ℝ) else 0) - w p) +
    ((if q ≤ p then (1 : ℝ) else 0) - w q) = 1 - w p - w q := by
  rcases lt_or_gt_of_ne hne with h | h
  · rw [if_pos h.le, if_neg (not_le_of_gt h)]
    ring
  · rw [if_neg (not_le_of_gt h), if_pos h.le]
    ring

/-- In the limiting weights with Y = X^(1/6), a positive two-active
contribution forces both least factors above the fourth root and
the larger above the cube root. Here u and v are reciprocal exponents. -/
theorem positive_pair {u v : ℝ} (hu : 2 ≤ u) (hv : 2 ≤ v)
    (h : 0 < 1 - u / 6 - v / 6) :
    u < 4 ∧ v < 4 ∧ (u < 3 ∨ v < 3) ∧ u * v < 9 := by
  refine ⟨by linarith, by linarith, ?_, ?_⟩
  · by_contra! hn
    linarith
  · nlinarith [sq_nonneg (u - v), mul_pos (show 0 < 6 - u - v by linarith)
      (show 0 < 6 + u + v by linarith)]

/-- A check on the precision of the proposed decimal target. -/
theorem decimal_gap {c : ℝ} (lo : 0.56145948356 ≤ c) (hi : c ≤ 0.56145948357) :
    0.00000000127 < (2*c - c^2/2) - 0.96530059 ∧
    (2*c - c^2/2) - 0.96530059 < 0.00000000130 := by
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi),
    sq_nonneg (c - 0.56145948356)]

end
end BitstringSieve.InverseProjection
