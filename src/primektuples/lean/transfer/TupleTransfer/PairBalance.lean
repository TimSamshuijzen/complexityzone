import TupleTransfer.ConditionedSieve
import TupleTransfer.CubicReference

/-!
# Signed cancellation inside a double intersection

Conditioning on i and j, the remaining frequency excludes both trials.
The coefficient of the double discrepancy pays for extra third hits
in the same cell. Optimizing the reciprocal line adds a nonnegative
saving, with no division by the observed cell size in the identity.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {H S I J : Finset ℕ} {x u v y i j n k : ℕ} {A M a b : ℝ}
variable {U V : ℕ → Finset ℕ}

variable {f : ℕ → ℝ}

def baseIndex (I : Finset ℕ) (j : ℕ) := if j ∈ I then 3 else 2

def conditionalMean (I : Finset ℕ) (f : ℕ → ℝ) (i j : ℕ) :=
  (1 + if j ∈ I then (1:ℝ) else 0) + ∑ r ∈ (I.erase i).erase j, f r

def benchmark (I : Finset ℕ) (f : ℕ → ℝ) (i j : ℕ) :=
  lineValue (baseIndex I j) 1 (conditionalMean I f i j)

def thirdError (C I : Finset ℕ) (U : ℕ → Finset ℕ) (f : ℕ → ℝ) (i j : ℕ) :=
  ∑ r ∈ (I.erase i).erase j, (((C.filter fun n => r ∈ U n).card:ℝ) - C.card * f r)

def lineGain (C I : Finset ℕ) (U : ℕ → Finset ℕ) (j : ℕ) :=
  credit C U - lineValue (baseIndex I j) C.card (hitTotal C U)

def pairError (S I : Finset ℕ) (U V : ℕ → Finset ℕ) (f : ℕ → ℝ) (i j : ℕ) :=
  S.card * (f i * f j * benchmark I f i j) - pairCredit S U V i j

theorem gain_nn (S I : Finset ℕ) (U V : ℕ → Finset ℕ) (i j : ℕ) :
    0 ≤ lineGain (twoHits S U V i j) I U j := by
  refine sub_nonneg.mpr (credit_ge twoHits_pos ?_)
  unfold baseIndex
  split <;> decide

theorem pair_balance (hu : ∀ n, U n ⊆ I) (h : ∀ n, U n = V n ∩ I)
    (hi : i ∈ I) (hj : j ≠ i) (S : Finset ℕ) (f : ℕ → ℝ) :
    let C := twoHits S U V i j
    let k := (baseIndex I j:ℝ)
    pairError S I U V f i j = thirdError C I U f i j / (k*(k+1)) -
      benchmark I f i j * (C.card - S.card * f i * f j) - lineGain C I U j := by
  intro C k
  have he : hitTotal C U = C.card * conditionalMean I f i j + thirdError C I U f i j := by
    have hh := conditional_thirds hu h S i j hi hj
    rw [conditionalMean,thirdError,sum_sub_distrib,← mul_sum,mul_add]
    change hitTotal C U = C.card * (1 + if j ∈ I then (1:ℝ) else 0) + _ at hh
    linarith only [hh]
  unfold pairError pairCredit lineGain benchmark lineValue
  rw [he]
  unfold k C
  ring

def pairReference (I J : Finset ℕ) (f : ℕ → ℝ) :=
  1 - (∑ i ∈ J, f i) + ∑ i ∈ I, ∑ j ∈ J.erase i, f i * f j * benchmark I f i j

def conditionedGap (H : Finset ℕ) (x u v y : ℕ) :=
  momentError H x u y 1 + ∑ i ∈ stages u v, ∑ j ∈ (stages u y).erase i,
    pairError (sifted H u x) (stages u v) (obstructions H u v) (obstructions H u y) (freq H) i j

theorem gap_identity (H : Finset ℕ) (x u v y : ℕ) :
    pairReference (stages u v) (stages u y) (freq H) * roughCount H u x -
      conditionedGap H x u v y =
      roughCount H u x - hitMoment H x u y 1 + conditioned H x u v y := by
  rw [conditionedGap,moment_error_eq,distinct_one]
  simp only [pairReference,pairError,sum_sub_distrib,← mul_sum,conditioned,credits,roughCount]
  ring

theorem conditioned_bound (H : Finset ℕ) (x : ℕ) (hu : u ≤ v) (hv : v ≤ y) :
    pairReference (stages u v) (stages u y) (freq H) * roughCount H u x ≤
      roughCount H y x + conditionedGap H x u v y := by
  rw [← sub_le_iff_le_add,gap_identity]
  exact conditioned_sieve H x hu hv

end
end TupleTransfer.Lower.Collision
