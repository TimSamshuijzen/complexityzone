import Mathlib.NumberTheory.Chebyshev
import Mathlib.Data.Nat.Totient
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! A common statement for the two Lean packages. A sum of von Mangoldt
weights over a reduced residue class includes the proper prime powers. -/

open Finset Filter Real
open scoped ArithmeticFunction
noncomputable section
namespace TupleTransfer.MeanSquare

def RootBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ q a t : ℕ, 0 < q → a.Coprime q → 2 ≤ t →
    |(∑ k ∈ (range (t+1)).filter (fun k => k % q = a % q), Λ k) -
       (t:ℝ) / q.totient| ≤ C * √(t:ℝ) * (log (2 * (q:ℝ) * (t:ℝ)))^2

namespace RootBound

def primeSum (t q a : ℕ) :=
  ∑ n ∈ Icc 1 t, if n.Prime ∧ n ≡ a [MOD q] then log n else 0

lemma theta_diff {t : ℕ} (ht : 2 ≤ t) (q a : ℕ) :
    |(∑ k ∈ (range (t+1)).filter (fun k => k % q = a % q), Λ k) -
      primeSum t q a| ≤ 2*√(t:ℝ)*log t := by
  have hc := Chebyshev.psi_sub_theta_le (x:=t)
    (by exact_mod_cast (show 1 ≤ t by omega))
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime,Nat.floor_natCast,sum_filter] at hc
  rw [sum_filter,primeSum,Nat.range_succ_eq_Icc_zero,
    show Icc 0 t = insert 0 (Icc 1 t) by ext; simp;omega,
    sum_insert (by simp)]
  simp only [ArithmeticFunction.map_zero,ite_self,zero_add]
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ hc)
  refine sum_le_sum fun n _ => ?_
  by_cases hp : n.Prime
  · simp [hp,ArithmeticFunction.vonMangoldt_apply_prime hp,Nat.ModEq]
  simp [hp]
  split <;> simp [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
    ArithmeticFunction.vonMangoldt_nonneg]

theorem theta (h : RootBound) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ log N → ∀ t q a : ℕ, 2 ≤ t → t ≤ N →
      0 < q → q ≤ N → a.Coprime q →
        |primeSum t q a - (t:ℝ)/q.totient| ≤ C*√(N:ℝ)*(log N)^2 := by
  obtain ⟨C,hC,he⟩ := h
  refine ⟨2+9*C,by positivity,?_⟩
  intro N hg t q a ht hn hq hQ ha
  have ht' : (2:ℝ) ≤ t := by exact_mod_cast ht
  have hN : (2:ℝ) ≤ N := by exact_mod_cast ht.trans hn
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  have h1 : 0 ≤ log t := Real.log_nonneg (by linarith)
  have h2 : log t ≤ log N := Real.log_le_log (by linarith) (by exact_mod_cast hn)
  have h3 : 0 ≤ log (2*(q:ℝ)*t) := Real.log_nonneg (by
    exact_mod_cast (show 1 ≤ 2*q*t from Nat.succ_le_of_lt (by positivity)))
  have h4 : log (2*(q:ℝ)*t) ≤ 3*log N := by
    calc
      _ ≤ log ((N:ℝ)^3) := by
        apply Real.log_le_log (by positivity)
        rw [show (N:ℝ)^3 = N*N*(N:ℝ) by ring]
        gcongr
      _ = _ := by rw [Real.log_pow];norm_num
  have hp := theta_diff ht q a
  rw [abs_sub_comm] at hp
  refine (abs_sub_le _ _ _).trans ((add_le_add hp (he q a t hq ha ht)).trans ?_)
  have h5 := h2.trans (le_self_pow₀ hg (by decide : 2 ≠ 0))
  calc
    _ ≤ 2*√(N:ℝ)*(log N)^2 + C*√(N:ℝ)*(3*log N)^2 := by gcongr
    _ = _ := by ring

end RootBound

end TupleTransfer.MeanSquare
