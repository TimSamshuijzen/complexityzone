import BitstringSieve.ProperProducts

/-!
See CENTRAL_DIVISORS.md. Finite checks for the two-divisor
correlation. The inverse-sum and progression estimates are
external to this file.
-/
open Finset
namespace BitstringSieve.CentralDivisors
noncomputable section

/-- Inclusion-exclusion through degree h on a block with n hits. -/
def truncSum (n h : ℕ) : ℝ :=
  ∑ i ∈ range (h+1), (-1:ℝ)^i * n.choose i

theorem positive_hits (n h : ℕ) :
    truncSum (n+1) h = (-1:ℝ)^h * n.choose h := by
  induction h with
  | zero => simp [truncSum]
  | succ h ih =>
    unfold truncSum at *
    rw [sum_range_succ, ih, Nat.choose_succ_succ, Nat.cast_add, pow_succ]
    ring

theorem block (n j : ℕ) :
    let error := truncSum n (2*j) - (if n = 0 then (1:ℝ) else 0)
    0 ≤ error ∧ error ≤ n.choose (2*j+1) := by
  dsimp only
  cases n with
  | zero =>
    have hz : truncSum 0 (2*j) = 1 := by
      unfold truncSum
      rw [sum_eq_single_of_mem 0 (by simp)]
      · simp
      · intro i _ hi
        rw [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hi)]
        simp
    simp [hz]
  | succ n =>
    rw [positive_hits, pow_mul]
    simp only [Nat.succ_ne_zero, if_false, sub_zero, neg_one_sq, one_pow, one_mul]
    constructor
    · positivity
    · exact_mod_cast (show n.choose (2*j) ≤ (n+1).choose (2*j+1) by
        rw [Nat.choose_succ_succ]; omega)

/-- Pay for a single bad block, with upper weights at all
remaining blocks. The bound is pointwise. -/
theorem one_bad {ι : Type*} (I : Finset ι) (u v e : ι → ℝ)
    (hv : ∀ i ∈ I, 0 ≤ v i) (hu : ∀ i ∈ I, v i ≤ u i)
    (he : ∀ i ∈ I, u i - v i ≤ e i) [DecidableEq ι] :
    (∏ i ∈ I, u i) - (∏ i ∈ I, v i) ≤
      ∑ i ∈ I, e i * ∏ j ∈ I.erase i, u j := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a I ha ih =>
    have hv' := fun i (hi : i ∈ I) => hv i (mem_insert_of_mem hi)
    have hu' := fun i (hi : i ∈ I) => hu i (mem_insert_of_mem hi)
    have he' := fun i (hi : i ∈ I) => he i (mem_insert_of_mem hi)
    have h₀ := hv a (mem_insert_self _ _)
    have h₁ := hu a (mem_insert_self _ _)
    have h₂ := he a (mem_insert_self _ _)
    have hI : (∏ i ∈ I, v i) ≤ ∏ i ∈ I, u i := prod_le_prod hv' hu'
    have hE := mul_le_mul h₂ hI (prod_nonneg hv') ((sub_nonneg.mpr h₁).trans h₂)
    have hU := mul_le_mul_of_nonneg_left (ih hv' hu' he') (h₀.trans h₁)
    rw [prod_insert ha, prod_insert ha, sum_insert ha, erase_insert ha]
    have hsum : (∑ i ∈ I, e i * ∏ j ∈ (insert a I).erase i, u j) =
        u a * ∑ i ∈ I, e i * ∏ j ∈ I.erase i, u j := by
      rw [mul_sum]
      refine sum_congr rfl fun i hi => ?_
      have hn : i ≠ a := fun e => ha (e ▸ hi)
      rw [erase_insert_of_ne hn.symm, prod_insert (fun h => ha (mem_of_mem_erase h))]
      ring
    rw [hsum]
    linarith

/-- All four exponents after zero padding to X^z. The fourth
uses the weaker square root of A/N. -/
theorem square_exponents {z : ℝ} (hz : z < 207/389) :
    (2-1/12-2*(1/3))*z < 1-1/3 ∧
    (2-25/286-2*(79/286))*z < 1-79/286 ∧
    (2-3/28-2*(79/700))*z < 1-79/700 ∧
    (2-1/2-2*(-1/2))*z < 1-(-1/2) := by
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem rectangle_exponents {u v : ℝ} (hu : u ≤ v)
    (h₁ : 2*u + 13*v < 8) (h₂ : 64*u + 325*v < 207) :
    (1-1/12)*v + (1/2-1/3)*(u+v) < 1-1/3 ∧
    (1-25/286)*v + (1/2-79/286)*(u+v) < 1-79/286 ∧
    (1-3/28)*v + (1/2-79/700)*(u+v) < 1-79/700 ∧
    (1-1/2)*v + (1/2-(-1/2))*(u+v) < 1-(-1/2) := by
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

def allowed (u v t : ℚ) : Prop :=
  u ≤ v ∧ 2*u + 13*v < 8 ∧ 64*u + 325*v < 207 ∧ 389*u + 468*t < 207

theorem tiers :
    allowed (50/100) (538/1000) (26/1000) ∧
    allowed (51/100) (536/1000) (18/1000) ∧
    allowed (52/100) (534/1000) (1/100) ∧
    allowed (53/100) (5325/10000) (17/10000) ∧
    allowed (532/1000) (532/1000) (1/10000) := by norm_num [allowed]

/-- a and b are the two middle divisor sums, c and d the high
ones. x and y flag a small prime on the respective integers. -/
theorem split (a b c d x y : ℝ) :
    (a+c)*(b+d) = a*b + x*c*b + a*y*d +
        (c*d + (1-x)*c*b + a*(1-y)*d) := by ring

/-- The extra square-root cost after separating a fixed residue
by multiplicative characters. Parseval supplies the hypothesis. -/
theorem character_cost {ι : Type*} (I : Finset ι) (c : ι → ℝ)
    (h : (∑ i ∈ I, c i ^ 2) ≤ 1) :
    (∑ i ∈ I, c i)^2 ≤ (I.card : ℝ) := by
  have he : (∑ i ∈ I, c i)^2 ≤ (I.card:ℝ)*(∑ i ∈ I, c i ^ 2) := by
    simpa using sum_mul_sq_le_sq_mul_sq I (fun _ => (1:ℝ)) c
  have hn : (0:ℝ) ≤ I.card := Nat.cast_nonneg _
  exact he.trans (by simpa using mul_le_mul_of_nonneg_left h hn)

/-- The two largest divisors have length at most X^v.
All remaining prescribed congruences use modulus at most X^g. -/
theorem extra_exponents {v g : ℝ} (hg : 0 ≤ g)
    (h₁ : 15*v + 25*g < 8) (h₂ : 389*v + 611*g < 207) :
    (2-1/12-2*(1/3))*v + (5/2-1/12-1/3)*g < 1-1/3 ∧
    (2-25/286-2*(79/286))*v + (5/2-25/286-79/286)*g < 1-79/286 ∧
    (2-3/28-2*(79/700))*v + (5/2-3/28-79/700)*g < 1-79/700 ∧
    (2-1/2-2*(-1/2))*v + (5/2-1/2-(-1/2))*g < 1-(-1/2) := by
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

def extra (v g : ℚ) : Prop := 15*v + 25*g < 8 ∧ 389*v + 611*g < 207

theorem extra_tiers :
    extra (50/100) (199/10000) ∧
    extra (51/100) (139/10000) ∧
    extra (52/100) (77/10000) ∧
    extra (53/100) (135/100000) ∧
    extra (532/1000) (8/100000) := by norm_num [extra]

end
end BitstringSieve.CentralDivisors
