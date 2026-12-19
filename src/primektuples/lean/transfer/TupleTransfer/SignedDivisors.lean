import BitstringSieve.Main
import Mathlib.NumberTheory.VonMangoldt

/-!
# The signed proper-divisor correlation at shift two

The hypothesis contains the error of the complementary range explicitly.
No analytic estimate from PROPER_PRODUCTS.md is an axiom here.
-/

open Filter Finset BitstringSieve
open scoped ArithmeticFunction Classical

namespace TupleTransfer.FixedGap
noncomputable section

/-- Sieve the product and keep only squarefree members. -/
def starts (s X : ℕ) :=
  (Ioc X (2*X)).filter fun n =>
    Squarefree n ∧ Squarefree (n+2) ∧ X < n.minFac^s ∧ X < (n+2).minFac^s

def weight (n d : ℕ) : ℝ := (μ d : ℝ) * Real.log (n / d : ℕ)

def largePart (X n : ℕ) :=
  ∑ d ∈ n.divisors with X^49 < d^100, weight n d

def smallPart (X n : ℕ) :=
  ∑ d ∈ n.divisors with ¬ X^49 < d^100, weight n d

/-- The two large divisors in CENTRAL_DIVISORS.md (1). -/
def tail (s X : ℕ) :=
  ∑ n ∈ starts s X, largePart X n * largePart X (n+2)

/-- The three disjoint complementary rectangles, with no prime indicator. -/
def rest (s X : ℕ) :=
  ∑ n ∈ starts s X, (smallPart X n * smallPart X (n+2) +
    smallPart X n * largePart X (n+2) + largePart X n * smallPart X (n+2))

/-- The project's open fixed-gap estimate. Take X to infinity first.
The second term retains the analytic input still outside Lean. -/
def SignedDivisorEstimate : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ s in atTop, ∀ᶠ X in atTop,
    |tail s X| + |rest s X - 2*twinConstant*X| ≤ ε*X

theorem divisor_split (X n : ℕ) :
    largePart X n + smallPart X n = Λ n := by
  unfold largePart smallPart
  rw [sum_filter_add_sum_filter_not, ← ArithmeticFunction.moebius_mul_log_eq_vonMangoldt,
    ArithmeticFunction.mul_apply]
  simp only [ArithmeticFunction.intCoe_apply, ArithmeticFunction.log_apply]
  exact (Nat.sum_divisorsAntidiagonal fun d a => (μ d : ℝ) * Real.log a).symm

theorem identity (s X : ℕ) :
    tail s X + rest s X = ∑ n ∈ starts s X, Λ n * Λ (n+2) := by
  rw [tail,rest,← sum_add_distrib]
  exact sum_congr rfl fun n _ => by
    rw [← divisor_split X n, ← divisor_split X (n+2)]
    ring

def twinWeight (n : ℕ) : ℝ :=
  if n.Prime ∧ (n+2).Prime then Real.log n * Real.log (n+2:ℕ) else 0

def dyadic (X : ℕ) := ∑ n ∈ Ioc X (2*X), twinWeight n

theorem exact_dyadic {s : ℕ} (hs : 1 ≤ s) (X : ℕ) :
    tail s X + rest s X = dyadic X := by
  rw [identity,starts,sum_filter,dyadic]
  refine sum_congr rfl fun n hn => ?_
  by_cases hp : n.Prime ∧ (n+2).Prime
  · have hl := (mem_Ioc.mp hn).1
    have hc : Squarefree n ∧ Squarefree (n+2) ∧ X < n.minFac^s ∧ X < (n+2).minFac^s := by
      rw [hp.1.minFac_eq,hp.2.minFac_eq]
      exact ⟨(Nat.squarefree_and_prime_pow_iff_prime.mpr hp.1).1,
        (Nat.squarefree_and_prime_pow_iff_prime.mpr hp.2).1,
        hl.trans_le (Nat.le_self_pow (by omega) _),
        lt_of_lt_of_le (by omega : X < n+2) (Nat.le_self_pow (by omega) _)⟩
    rw [if_pos hc, twinWeight, if_pos hp, ArithmeticFunction.vonMangoldt_apply_prime hp.1,
      ArithmeticFunction.vonMangoldt_apply_prime hp.2]
  rw [twinWeight,if_neg hp]
  split_ifs with hc
  · by_contra h
    obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp h
    exact hp ⟨Nat.squarefree_and_prime_pow_iff_prime.mp
      ⟨hc.1,ArithmeticFunction.vonMangoldt_ne_zero_iff.mp ha⟩,
      Nat.squarefree_and_prime_pow_iff_prime.mp
      ⟨hc.2.1,ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hb⟩⟩
  rfl

theorem dyadic_estimate (h : SignedDivisorEstimate) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, |dyadic X - 2*twinConstant*X| ≤ ε*X := by
  obtain ⟨s,hb,hs⟩ := ((h ε he).and (eventually_ge_atTop 1)).exists
  filter_upwards [hb] with X hx
  rw [← exact_dyadic hs, add_sub_assoc]
  exact (abs_add_le _ _).trans hx

theorem twins (h : SignedDivisorEstimate) : InfinitelyManyPrimeTuples {0,2} := by
  intro B
  obtain ⟨X,hx,hb⟩ := ((dyadic_estimate h _ twinConstant_pos).and
    (eventually_gt_atTop B)).exists
  have hp : (0:ℝ) < X := by exact_mod_cast (Nat.zero_le B).trans_lt hb
  have hn : dyadic X ≠ 0 := by
    have := (abs_le.mp hx).1
    have := mul_pos twinConstant_pos hp
    linarith
  obtain ⟨n,hmem,hw⟩ := exists_ne_zero_of_sum_ne_zero hn
  have hpr : n.Prime ∧ (n+2).Prime := by
    by_contra hf
    exact hw (if_neg hf)
  exact ⟨n,(hb.trans (mem_Ioc.mp hmem).1).le,by simp [hpr.1,hpr.2]⟩

end
end TupleTransfer.FixedGap
