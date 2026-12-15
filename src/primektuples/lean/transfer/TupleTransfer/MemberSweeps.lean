import TupleTransfer.FactorMarks
import TupleTransfer.FirstFactorWheel
import TupleTransfer.CreditMargins

/-!
# Two weights on the same initial segment of the wheel

Only first factors through sqrt((x+2)/p) can affect either answer.
The strict test counts triples. The weak test removes false positives
from the elementary one-hit window, including repeated factors.
-/

open Filter Topology Real
open Finset BitstringSieve

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {x u v w y i j k n m h p q d a b t L M : ℕ}

variable {A B C I : Finset ℕ}

def markDepth (x p : ℕ) := ((x+2)/p).sqrt

theorem mark_in_range (hp : 0 < p) (hm : m ≤ x+2) (hr : p*q^2 ≤ m) :
    q ≤ markDepth x p := by
  apply Nat.le_sqrt.mpr
  rw [← sq,Nat.le_div_iff_mul_le hp,mul_comm]
  exact hr.trans hm

def threeSweep (x p h : ℕ) (A : Finset ℕ) :=
  wheelSweep A h (fun n r => if p*r^2 < n+h then 1 else 0) (markDepth x p)

def oneSweep (x p h : ℕ) (A : Finset ℕ) :=
  tally A (fun n => soloWindow x.sqrt p (n+h)) -
    wheelSweep A h (fun n r => if soloWindow x.sqrt p (n+h) ∧ p*r^2 ≤ n+h then 1 else 0)
      (markDepth x p)

theorem threeSweep_eq (hp : 0 < p) (hm : ∀ n ∈ A, n+h ≠ 1)
    (hu : ∀ n ∈ A, n+h ≤ x+2) :
    threeSweep x p h A = tally A (fun n => p*(n+h).minFac^2 < n+h) := by
  rw [threeSweep,wheel_sweep hm]
  refine sum_congr rfl fun n hn => ?_
  by_cases he : p*(n+h).minFac^2 < n+h
  · simp [he,mark_in_range hp (hu n hn) he.le]
  simp [he]

theorem oneSweep_eq (hp : 0 < p) (hm : ∀ n ∈ A, n+h ≠ 1)
    (hu : ∀ n ∈ A, n+h ≤ x+2) :
    oneSweep x p h A =
      tally A (fun n => n+h < p*(n+h).minFac^2 ∧ soloWindow x.sqrt p (n+h)) := by
  rw [oneSweep,wheel_sweep hm,tally,← sum_sub_distrib]
  refine sum_congr rfl fun n hn => ?_
  rcases le_or_gt (p*(n+h).minFac^2) (n+h) with he|he
  · simp [he,not_lt.mpr he,mark_in_range hp (hu n hn) he]
  simp [he,not_le.mpr he]

def sweepMargins (x p q : ℕ) (A : Finset ℕ) : HitMargins :=
  ⟨A.card, oneSweep x p 0 A, oneSweep x q 2 A, threeSweep x p 0 A, threeSweep x q 2 A⟩

end
end TupleTransfer.Lower.Collision
