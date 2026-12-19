/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

-- Adapted for Lean 4.32.2. See SOURCES.md for sources and changes.
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MeanSquare.Vaughan.Convolution


namespace Cslib.NumberTheory.VaughanIdentity

open scoped ArithmeticFunction ArithmeticFunction.zeta ArithmeticFunction.Moebius BigOperators
open ArithmeticFunction Finset

/-! ### Convolution summation over `Ioc 0 N` -/

/-- Rearranges a double sum over `n ∈ Ioc 0 N` and `(a, b) ∈ n.divisorsAntidiagonal` into
`a ∈ Ioc 0 N` and `b ∈ Ioc 0 (N / a)`. -/
theorem sum_Ioc_antidiagonal_eq {M : Type*} [AddCommMonoid M] (N : ℕ) (f : ℕ → ℕ → M) :
    ∑ n ∈ Ioc 0 N, ∑ x ∈ n.divisorsAntidiagonal, f x.1 x.2 =
      ∑ a ∈ Ioc 0 N, ∑ b ∈ Ioc 0 (N / a), f a b := by
  have hL : ∑ n ∈ Ioc 0 N, ∑ x ∈ n.divisorsAntidiagonal, f x.1 x.2 =
      ∑ p ∈ (Ioc 0 N).sigma (fun n => n.divisorsAntidiagonal), f p.2.1 p.2.2 :=
    Finset.sum_sigma' (Ioc 0 N) (fun n => n.divisorsAntidiagonal) (fun _ x => f x.1 x.2)
  have hR : ∑ a ∈ Ioc 0 N, ∑ b ∈ Ioc 0 (N / a), f a b =
      ∑ q ∈ (Ioc 0 N).sigma (fun a => Ioc 0 (N / a)), f q.1 q.2 :=
    Finset.sum_sigma' (Ioc 0 N) (fun a => Ioc 0 (N / a)) (fun a b => f a b)
  rw [hL, hR]
  refine Finset.sum_bij (fun p _ => ⟨p.2.1, p.2.2⟩) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro ⟨n, a, b⟩ hp
    rw [Finset.mem_sigma, Finset.mem_Ioc, Nat.mem_divisorsAntidiagonal] at hp
    have ha : 0 < a := Nat.pos_of_ne_zero (mul_ne_zero_iff.mp (hp.2.1 ▸ hp.1.1.ne')).1
    have hb : 0 < b := Nat.pos_of_ne_zero (mul_ne_zero_iff.mp (hp.2.1 ▸ hp.1.1.ne')).2
    have haN : a ≤ N := (Nat.le_mul_of_pos_right a hb).trans (hp.2.1.symm ▸ hp.1.2)
    have hbN : b ≤ N / a :=
      (Nat.le_div_iff_mul_le ha).mpr (by rw [mul_comm, hp.2.1]; exact hp.1.2)
    exact Finset.mem_sigma.mpr ⟨Finset.mem_Ioc.mpr ⟨ha, haN⟩, Finset.mem_Ioc.mpr ⟨hb, hbN⟩⟩
  · intro ⟨n₁, ⟨a₁, b₁⟩⟩ hp₁ ⟨n₂, ⟨a₂, b₂⟩⟩ hp₂ h
    rw [Finset.mem_sigma, Nat.mem_divisorsAntidiagonal] at hp₁ hp₂
    have ha : a₁ = a₂ := congrArg Sigma.fst h
    have hb : b₁ = b₂ := congrArg Sigma.snd h
    have hn₁ : a₁ * b₁ = n₁ := hp₁.2.1
    have hn₂ : a₂ * b₂ = n₂ := hp₂.2.1
    have hn : n₁ = n₂ := by rw [← hn₁, ← hn₂, ha, hb]
    subst hn; subst ha; subst hb; rfl
  · intro ⟨a, b⟩ hq
    rw [Finset.mem_sigma, Finset.mem_Ioc, Finset.mem_Ioc] at hq
    have habN : a * b ≤ N := by
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hq.1.1).mp hq.2.2
    have hpos : 0 < a * b := Nat.mul_pos hq.1.1 hq.2.1
    refine ⟨⟨a * b, (a, b)⟩, Finset.mem_sigma.mpr ⟨Finset.mem_Ioc.mpr ⟨hpos, habN⟩,
      Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, hpos.ne'⟩⟩, rfl⟩

/-- Expands `∑ n ∈ Ioc 0 N, (f * g) n • φ n` as a nested sum over `a ∈ Ioc 0 N` and
`b ∈ Ioc 0 (N / a)`. -/
theorem sum_Ioc_mul_smul_eq {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (N : ℕ) (f g : ArithmeticFunction R) (φ : ℕ → M) :
    ∑ n ∈ Ioc 0 N, (f * g) n • φ n =
      ∑ a ∈ Ioc 0 N, f a • ∑ b ∈ Ioc 0 (N / a), g b • φ (a * b) := by
  have h1 : ∀ n ∈ Ioc 0 N, (f * g) n • φ n =
      ∑ x ∈ n.divisorsAntidiagonal, f x.1 • (g x.2 • φ (x.1 * x.2)) := fun n _ => by
    rw [ArithmeticFunction.mul_apply, Finset.sum_smul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [smul_smul, (Nat.mem_divisorsAntidiagonal.mp hx).1]
  rw [Finset.sum_congr rfl h1,
    sum_Ioc_antidiagonal_eq N (fun a b => f a • (g b • φ (a * b)))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.smul_sum]

/-! ### Dirichlet's hyperbola identity -/

private theorem sum_Ioc_swap_Ioc_div {M : Type*} [AddCommMonoid M]
    {U V N : ℕ} (hUV_gt : N < (U + 1) * (V + 1)) (f : ℕ → ℕ → M) :
    ∑ a ∈ Ioc U N, ∑ b ∈ Ioc 0 (N / a), f a b =
      ∑ b ∈ Ioc 0 V, ∑ a ∈ Ioc U (N / b), f a b := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ => ⟨p.2, p.1⟩) ?_
    (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h => by cases h; rfl) ?_ (fun _ _ => rfl)
  · intro ⟨a, b⟩ hp
    rw [Finset.mem_sigma, Finset.mem_Ioc, Finset.mem_Ioc] at hp
    have ha_pos : 0 < a := lt_of_le_of_lt (Nat.zero_le U) hp.1.1
    have hab : a * b ≤ N := by rw [mul_comm]; exact (Nat.le_div_iff_mul_le ha_pos).mp hp.2.2
    have hbV : b ≤ V := by
      by_contra! hb
      exact absurd hab (not_le.mpr (lt_of_lt_of_le hUV_gt (Nat.mul_le_mul hp.1.1 hb)))
    exact Finset.mem_sigma.mpr ⟨Finset.mem_Ioc.mpr ⟨hp.2.1, hbV⟩,
      Finset.mem_Ioc.mpr ⟨hp.1.1, (Nat.le_div_iff_mul_le hp.2.1).mpr hab⟩⟩
  · intro ⟨b, a⟩ hq
    rw [Finset.mem_sigma, Finset.mem_Ioc, Finset.mem_Ioc] at hq
    have ha_pos : 0 < a := lt_of_le_of_lt (Nat.zero_le U) hq.2.1
    have hab : a * b ≤ N := (Nat.le_div_iff_mul_le hq.1.1).mp hq.2.2
    exact ⟨⟨a, b⟩, Finset.mem_sigma.mpr ⟨Finset.mem_Ioc.mpr ⟨hq.2.1,
      (Nat.le_mul_of_pos_right a hq.1.1).trans hab⟩, Finset.mem_Ioc.mpr ⟨hq.1.1,
      (Nat.le_div_iff_mul_le ha_pos).mpr (by rw [mul_comm]; exact hab)⟩⟩, rfl⟩

private theorem sum_Ioc_antidiagonal_split {M : Type*} [AddCommGroup M]
    {U V N : ℕ} (hUV_le : U * V ≤ N) (hUV_gt : N < (U + 1) * (V + 1)) (f : ℕ → ℕ → M) :
    ∑ a ∈ Ioc 0 N, ∑ b ∈ Ioc 0 (N / a), f a b =
      ∑ a ∈ Ioc 0 U, ∑ b ∈ Ioc 0 (N / a), f a b +
        ∑ b ∈ Ioc 0 V, ∑ a ∈ Ioc 0 (N / b), f a b -
        ∑ a ∈ Ioc 0 U, ∑ b ∈ Ioc 0 V, f a b := by
  by_cases hV0 : V = 0
  · subst hV0
    have hNU : N ≤ U := by simpa using hUV_gt
    have hsplit : ∑ a ∈ Ioc 0 U, ∑ b ∈ Ioc 0 (N / a), f a b =
        ∑ a ∈ Ioc 0 N, ∑ b ∈ Ioc 0 (N / a), f a b := by
      rw [← Finset.sum_Ioc_consecutive (fun a => ∑ b ∈ Ioc 0 (N / a), f a b) (Nat.zero_le N) hNU]
      have hzero : ∑ a ∈ Ioc N U, ∑ b ∈ Ioc 0 (N / a), f a b = 0 :=
        Finset.sum_eq_zero fun a ha => by
          rw [Nat.div_eq_of_lt (Finset.mem_Ioc.mp ha).1]; simp
      rw [hzero, add_zero]
    simp [hsplit]
  · have hUN : U ≤ N := le_trans (Nat.le_mul_of_pos_right U (Nat.pos_of_ne_zero hV0)) hUV_le
    have hsplit_a :=
      (Finset.sum_Ioc_consecutive (fun a => ∑ b ∈ Ioc 0 (N / a), f a b) (Nat.zero_le U) hUN).symm
    have hsplit_b : ∀ b ∈ Ioc 0 V, ∑ a ∈ Ioc 0 (N / b), f a b =
        ∑ a ∈ Ioc 0 U, f a b + ∑ a ∈ Ioc U (N / b), f a b := fun b hb => by
      have hUb : U ≤ N / b := (Nat.le_div_iff_mul_le (Finset.mem_Ioc.mp hb).1).mpr
        ((Nat.mul_le_mul_left U (Finset.mem_Ioc.mp hb).2).trans hUV_le)
      exact (Finset.sum_Ioc_consecutive (fun a => f a b) (Nat.zero_le U) hUb).symm
    rw [hsplit_a, sum_Ioc_swap_Ioc_div hUV_gt f,
      Finset.sum_congr rfl (fun b hb => hsplit_b b hb), Finset.sum_add_distrib,
      Finset.sum_comm (s := Ioc 0 V) (t := Ioc 0 U)]
    abel

/-- Foundational algebraic step toward `#17963`: Dirichlet's hyperbola identity for a
convolution `f * g` over `Ioc 0 N` when `U * V ≤ N < (U + 1) * (V + 1)` (after [Davenport2000];
[IwaniecKowalski2004]). -/
theorem sum_Ioc_mul_eq_hyperbola {R : Type*} [CommRing R] (f g : ArithmeticFunction R)
    {U V N : ℕ} (hUV_le : U * V ≤ N) (hUV_gt : N < (U + 1) * (V + 1)) :
    ∑ n ∈ Ioc 0 N, (f * g) n =
      ∑ a ∈ Ioc 0 U, f a * (∑ b ∈ Ioc 0 (N / a), g b) +
        ∑ b ∈ Ioc 0 V, g b * (∑ a ∈ Ioc 0 (N / b), f a) -
        (∑ a ∈ Ioc 0 U, f a) * (∑ b ∈ Ioc 0 V, g b) := by
  have hconv : ∑ n ∈ Ioc 0 N, (f * g) n =
      ∑ n ∈ Ioc 0 N, ∑ x ∈ n.divisorsAntidiagonal, f x.1 * g x.2 :=
    Finset.sum_congr rfl fun n _ => ArithmeticFunction.mul_apply
  rw [hconv, sum_Ioc_antidiagonal_eq N (fun a b => f a * g b),
    sum_Ioc_antidiagonal_split hUV_le hUV_gt (fun a b => f a * g b)]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => mul_comm _ _

/-- Foundational algebraic step toward `#17963`: Dirichlet's hyperbola divisor-sum identity
`∑ n ∈ Ioc 0 N, n.divisors.card = 2 * ∑ a ∈ Ioc 0 (Nat.sqrt N), (N / a) - (Nat.sqrt N) ^ 2`
(after [Davenport2000]; [IwaniecKowalski2004]). -/
theorem sum_Ioc_divisor_card_eq_hyperbola (N : ℕ) :
    ∑ n ∈ Ioc 0 N, n.divisors.card =
      2 * ∑ a ∈ Ioc 0 (Nat.sqrt N), (N / a) - (Nat.sqrt N) ^ 2 := by
  set U := Nat.sqrt N
  have hle : U * U ≤ N := Nat.sqrt_le N
  have hgt : N < (U + 1) * (U + 1) := Nat.lt_succ_sqrt N
  have hZ : ∑ n ∈ Ioc 0 N, (n.divisors.card : ℤ) =
      2 * ∑ a ∈ Ioc 0 U, ((N / a : ℕ) : ℤ) - ((U ^ 2 : ℕ) : ℤ) := by
    have hhyp := sum_Ioc_mul_eq_hyperbola (R := ℤ) (ζ : ArithmeticFunction ℤ)
      (ζ : ArithmeticFunction ℤ) hle hgt
    have hdiv : ∀ n ∈ Ioc 0 N, ((ζ * ζ : ArithmeticFunction ℤ) n) = (n.divisors.card : ℤ) := by
      intro n _
      rw [coe_zeta_mul_apply]
      have h1 : ∀ d ∈ n.divisors, (ζ : ArithmeticFunction ℤ) d = 1 := fun d hd =>
        by simp [zeta_apply_ne (Nat.pos_of_mem_divisors hd).ne']
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hconst : ∀ M : ℕ, ∑ a ∈ Ioc 0 M, (ζ : ArithmeticFunction ℤ) a = (M : ℤ) := fun M => by
      have h1 : ∀ a ∈ Ioc 0 M, (ζ : ArithmeticFunction ℤ) a = 1 := fun a ha => by
        simp [zeta_apply_ne (Finset.mem_Ioc.mp ha).1.ne']
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Nat.card_Ioc, tsub_zero, nsmul_eq_mul, mul_one]
    rw [Finset.sum_congr rfl hdiv] at hhyp
    rw [hhyp]
    simp_rw [hconst]
    have hmul_sum : ∀ a ∈ Ioc 0 U, (ζ : ArithmeticFunction ℤ) a * ((N / a : ℕ) : ℤ) =
        ((N / a : ℕ) : ℤ) := fun a ha => by
      rw [natCoe_apply, zeta_apply_ne (Finset.mem_Ioc.mp ha).1.ne', Nat.cast_one, one_mul]
    rw [Finset.sum_congr rfl hmul_sum]
    push_cast
    ring
  have hle_nat : U ^ 2 ≤ 2 * ∑ a ∈ Ioc 0 U, (N / a) := by
    have hterm : ∀ a ∈ Ioc 0 U, U ≤ N / a := fun a ha =>
      (Nat.le_div_iff_mul_le (Finset.mem_Ioc.mp ha).1).mpr
        ((Nat.mul_le_mul_left U (Finset.mem_Ioc.mp ha).2).trans hle)
    calc U ^ 2 = ∑ _a ∈ Ioc 0 U, U := by
          rw [Finset.sum_const, Nat.card_Ioc, tsub_zero, smul_eq_mul, sq]
      _ ≤ ∑ a ∈ Ioc 0 U, (N / a) := Finset.sum_le_sum hterm
      _ ≤ 2 * ∑ a ∈ Ioc 0 U, (N / a) := Nat.le_mul_of_pos_left _ (by omega)
  have hZ' : ((∑ n ∈ Ioc 0 N, n.divisors.card : ℕ) : ℤ) =
      ((2 * ∑ a ∈ Ioc 0 U, (N / a) - U ^ 2 : ℕ) : ℤ) := by
    rw [Nat.cast_sub hle_nat, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum]
    push_cast at hZ ⊢
    exact hZ
  exact Int.ofNat.inj hZ'

/-! ### Divisor moments and `ℓ²` coefficient bounds -/

/-- Submultiplicativity of the divisor count `d(a * b) ≤ d(a) * d(b)` for nonzero `a, b`. -/
theorem divisors_card_mul_le {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b).divisors.card ≤ a.divisors.card * b.divisors.card := by
  rw [← Finset.card_product]
  refine Finset.card_le_card_of_surjOn (fun p => p.1 * p.2) fun d hd => ?_
  obtain ⟨u, v, hu, hv, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul (Nat.mem_divisors.mp hd).1
  exact ⟨(u, v), Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hu, ha⟩,
    Nat.mem_divisors.mpr ⟨hv, hb⟩⟩, rfl⟩

private theorem sum_Ioc_inv_le_log_add_one (N : ℕ) :
    ∑ a ∈ Ioc 0 N, (a : ℝ)⁻¹ ≤ Real.log N + 1 := by
  rw [← Finset.Icc_succ_left_eq_Ioc, Order.succ_eq_add_one, zero_add]
  simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using
    (harmonic_le_one_add_log N).trans_eq (add_comm 1 _)

/-- Elementary upper bound `∑ n ∈ Ioc 0 N, d(n) ≤ N * (log N + 1)`. -/
theorem sum_Ioc_divisor_card_le (N : ℕ) :
    ∑ k ∈ Ioc 0 N, (k.divisors.card : ℝ) ≤ (N : ℝ) * (Real.log N + 1) := by
  have h1 : ∑ k ∈ Ioc 0 N, (k.divisors.card : ℝ) =
      ∑ a ∈ Ioc 0 N, ∑ _b ∈ Ioc 0 (N / a), (1 : ℝ) := by
    have hlhs : ∀ k ∈ Ioc 0 N, (k.divisors.card : ℝ) =
        ∑ _x ∈ k.divisorsAntidiagonal, (1 : ℝ) := fun k _ => by
      rw [Nat.sum_divisorsAntidiagonal (fun _ _ => (1 : ℝ)), Finset.sum_const, nsmul_eq_mul,
        mul_one]
    rw [Finset.sum_congr rfl hlhs, sum_Ioc_antidiagonal_eq N (fun _ _ => (1 : ℝ))]
  rw [h1]
  calc ∑ a ∈ Ioc 0 N, ∑ _b ∈ Ioc 0 (N / a), (1 : ℝ)
      = ∑ a ∈ Ioc 0 N, ((N / a : ℕ) : ℝ) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_const, Nat.card_Ioc, tsub_zero, nsmul_eq_mul, mul_one]
    _ ≤ ∑ a ∈ Ioc 0 N, (N : ℝ) * (a : ℝ)⁻¹ := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [← div_eq_mul_inv]
        exact Nat.cast_div_le
    _ = (N : ℝ) * ∑ a ∈ Ioc 0 N, (a : ℝ)⁻¹ := (Finset.mul_sum _ _ _).symm
    _ ≤ (N : ℝ) * (Real.log N + 1) :=
        mul_le_mul_of_nonneg_left (sum_Ioc_inv_le_log_add_one N) (Nat.cast_nonneg N)

/-- Weighted divisor sum bound `∑ k ∈ Ioc 0 N, d(k) / k ≤ (log N + 1) ^ 2`. -/
theorem sum_Ioc_divisor_card_div_le (N : ℕ) :
    ∑ k ∈ Ioc 0 N, (k.divisors.card : ℝ) / k ≤ (Real.log N + 1) ^ 2 := by
  have h1 : ∑ k ∈ Ioc 0 N, (k.divisors.card : ℝ) / k =
      ∑ a ∈ Ioc 0 N, ∑ b ∈ Ioc 0 (N / a), ((a : ℝ)⁻¹ * (b : ℝ)⁻¹) := by
    have hlhs : ∀ k ∈ Ioc 0 N, (k.divisors.card : ℝ) / k =
        ∑ x ∈ k.divisorsAntidiagonal, ((x.1 : ℝ)⁻¹ * (x.2 : ℝ)⁻¹) := fun k _ => by
      have hterm : ∀ d ∈ k.divisors, (d : ℝ)⁻¹ * ((k / d : ℕ) : ℝ)⁻¹ = (k : ℝ)⁻¹ := by
        intro d hd
        have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors hd).ne'
        rw [Nat.cast_div (Nat.dvd_of_mem_divisors hd) hd0, inv_div]
        field_simp [hd0]
      rw [Nat.sum_divisorsAntidiagonal (fun a b => (a : ℝ)⁻¹ * (b : ℝ)⁻¹),
        Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    rw [Finset.sum_congr rfl hlhs,
      sum_Ioc_antidiagonal_eq N (fun a b => (a : ℝ)⁻¹ * (b : ℝ)⁻¹)]
  rw [h1]
  calc ∑ a ∈ Ioc 0 N, ∑ b ∈ Ioc 0 (N / a), ((a : ℝ)⁻¹ * (b : ℝ)⁻¹)
      = ∑ a ∈ Ioc 0 N, (a : ℝ)⁻¹ * ∑ b ∈ Ioc 0 (N / a), (b : ℝ)⁻¹ := by
        refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ a ∈ Ioc 0 N, (a : ℝ)⁻¹ * ∑ b ∈ Ioc 0 N, (b : ℝ)⁻¹ := by
        refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.Ioc_subset_Ioc_right (Nat.div_le_self N a)) (fun _ _ _ => by positivity)
    _ = (∑ a ∈ Ioc 0 N, (a : ℝ)⁻¹) ^ 2 := by rw [← Finset.sum_mul, sq]
    _ ≤ (Real.log N + 1) ^ 2 := by
        have hnonneg : 0 ≤ ∑ a ∈ Ioc 0 N, (a : ℝ)⁻¹ := Finset.sum_nonneg fun _ _ => by positivity
        exact pow_le_pow_left₀ hnonneg (sum_Ioc_inv_le_log_add_one N) 2

/-- Foundational step toward `#17963`: classical second-moment bound for the divisor function
`∑ k ∈ Ioc 0 N, d(k) ^ 2 ≤ N * (log N + 1) ^ 3` (after [IwaniecKowalski2004];
[MontgomeryVaughan2007]). -/
theorem sum_Ioc_divisor_card_sq_le (N : ℕ) :
    ∑ k ∈ Ioc 0 N, (k.divisors.card : ℝ) ^ 2 ≤ (N : ℝ) * (Real.log N + 1) ^ 3 := by
  have hsq : ∀ k ∈ Ioc 0 N, (k.divisors.card : ℝ) ^ 2 ≤
      ∑ x ∈ k.divisorsAntidiagonal, (x.1.divisors.card : ℝ) * (x.2.divisors.card : ℝ) := by
    intro k hk
    have hk0 : k ≠ 0 := (Finset.mem_Ioc.mp hk).1.ne'
    have hle : ∀ d ∈ k.divisors, (k.divisors.card : ℝ) ≤
        (d.divisors.card : ℝ) * ((k / d).divisors.card : ℝ) := fun d hd => by
      have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
      have hnd0 : k / d ≠ 0 := (Nat.div_ne_zero_iff_of_dvd (Nat.dvd_of_mem_divisors hd)).mpr
        ⟨hk0, hd0⟩
      exact_mod_cast (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)) ▸
        divisors_card_mul_le hd0 hnd0
    calc (k.divisors.card : ℝ) ^ 2
        = ∑ _d ∈ k.divisors, (k.divisors.card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, sq]
      _ ≤ ∑ d ∈ k.divisors, (d.divisors.card : ℝ) * ((k / d).divisors.card : ℝ) :=
          Finset.sum_le_sum hle
      _ = ∑ x ∈ k.divisorsAntidiagonal, (x.1.divisors.card : ℝ) * (x.2.divisors.card : ℝ) :=
          (Nat.sum_divisorsAntidiagonal
            (fun a b => (a.divisors.card : ℝ) * (b.divisors.card : ℝ))).symm
  calc ∑ k ∈ Ioc 0 N, (k.divisors.card : ℝ) ^ 2
      ≤ ∑ k ∈ Ioc 0 N, ∑ x ∈ k.divisorsAntidiagonal,
          (x.1.divisors.card : ℝ) * (x.2.divisors.card : ℝ) := Finset.sum_le_sum hsq
    _ = ∑ a ∈ Ioc 0 N, (a.divisors.card : ℝ) * ∑ b ∈ Ioc 0 (N / a), (b.divisors.card : ℝ) := by
        rw [sum_Ioc_antidiagonal_eq N (fun a b => (a.divisors.card : ℝ) * (b.divisors.card : ℝ))]
        refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ a ∈ Ioc 0 N, (a.divisors.card : ℝ) *
          (((N / a : ℕ) : ℝ) * (Real.log (N / a : ℕ) + 1)) := by
        refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
          (sum_Ioc_divisor_card_le (N / a)) (Nat.cast_nonneg _)
    _ ≤ ∑ a ∈ Ioc 0 N, (a.divisors.card : ℝ) * (((N : ℝ) / a) * (Real.log N + 1)) := by
        refine Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have hpos : 0 < N / a := Nat.div_pos (Finset.mem_Ioc.mp ha).2 (Finset.mem_Ioc.mp ha).1
        have hlog : Real.log (N / a : ℕ) + 1 ≤ Real.log N + 1 := by
          linarith [Real.log_le_log (Nat.cast_pos.mpr hpos)
            (Nat.cast_le.mpr (Nat.div_le_self N a))]
        have hlog_nn : 0 ≤ Real.log (N / a : ℕ) + 1 := by
          linarith [Real.log_natCast_nonneg (N / a)]
        exact mul_le_mul Nat.cast_div_le hlog hlog_nn (by positivity)
    _ = (N : ℝ) * (Real.log N + 1) * ∑ a ∈ Ioc 0 N, (a.divisors.card : ℝ) / a := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by ring
    _ ≤ (N : ℝ) * (Real.log N + 1) * (Real.log N + 1) ^ 2 := by
        exact mul_le_mul_of_nonneg_left (sum_Ioc_divisor_card_div_le N) (by positivity)
    _ = (N : ℝ) * (Real.log N + 1) ^ 3 := by ring

/-- Second-moment bound for the von Mangoldt function:
`∑ n ∈ Ioc 0 N, Λ n ^ 2 ≤ (Real.log 4 + 4) * N * Real.log N` for `1 ≤ N`. -/
theorem sum_Ioc_vonMangoldt_sq_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Ioc 0 N, Λ n ^ 2 ≤ (Real.log 4 + 4) * (N : ℝ) * Real.log N := by
  have hlog_nonneg : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have hsq : ∑ n ∈ Ioc 0 N, Λ n ^ 2 ≤ Real.log N * ∑ n ∈ Ioc 0 N, Λ n := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn => ?_
    have hn_pos : 0 < n := (Finset.mem_Ioc.mp hn).1
    have hn_le : (n : ℝ) ≤ N := by exact_mod_cast (Finset.mem_Ioc.mp hn).2
    have hlog_n : Real.log n ≤ Real.log N := Real.log_le_log (Nat.cast_pos.mpr hn_pos) hn_le
    rw [sq, mul_comm (Real.log N)]
    exact mul_le_mul_of_nonneg_left (vonMangoldt_le_log.trans hlog_n) vonMangoldt_nonneg
  have hsum : ∑ n ∈ Ioc 0 N, Λ n ≤ (Real.log 4 + 4) * N := by
    have hpsi : ∑ n ∈ Ioc 0 N, Λ n = Chebyshev.psi N := by
      rw [Chebyshev.psi, Nat.floor_natCast]
    rw [hpsi]
    exact Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg N)
  calc ∑ n ∈ Ioc 0 N, Λ n ^ 2
      ≤ Real.log N * ∑ n ∈ Ioc 0 N, Λ n := hsq
    _ ≤ Real.log N * ((Real.log 4 + 4) * N) := mul_le_mul_of_nonneg_left hsum hlog_nonneg
    _ = (Real.log 4 + 4) * (N : ℝ) * Real.log N := by ring

/-- Second-moment bound for Vaughan Type II coefficients:
`∑ k ∈ Ioc 0 K, vaughanTypeIICoeff V k ^ 2 ≤ K * (log K + 1) ^ 3`. -/
theorem sum_Ioc_vaughanTypeIICoeff_sq_le (V K : ℕ) :
    ∑ k ∈ Ioc 0 K, (vaughanTypeIICoeff (R := ℝ) V k) ^ 2 ≤
      (K : ℝ) * (Real.log K + 1) ^ 3 := by
  calc ∑ k ∈ Ioc 0 K, (vaughanTypeIICoeff (R := ℝ) V k) ^ 2
      ≤ ∑ k ∈ Ioc 0 K, (k.divisors.card : ℝ) ^ 2 := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_vaughanTypeIICoeff_le_card_divisors V k) 2
    _ ≤ (K : ℝ) * (Real.log K + 1) ^ 3 := sum_Ioc_divisor_card_sq_le K

end Cslib.NumberTheory.VaughanIdentity
