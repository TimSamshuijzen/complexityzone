import Multisets.Population

/-!
# Additive relations in a cell

The set `relations` counts pairs of addends. The predicate `DoubleSum`
classifies sums, regardless of how many pairs give each one.
-/

namespace Multisets

/-- Count a pair only once by requiring the smaller addend to come first. -/
def SumPair (r k n a b : ℕ) : Prop :=
  InCell r k a ∧ InCell r k b ∧ a < b ∧ a + b = n

/-- The sum itself must also be an entry of the cell. -/
def DoubleSum (r k n : ℕ) : Prop :=
  InCell r k n ∧ ∃ a b c d, SumPair r k n a b ∧ SumPair r k n c d ∧ a < c

/-- Addends a < b such that a, b and a+b all belong to this cell. -/
noncomputable def relations (r k : ℕ) : Finset (ℕ × ℕ) :=
  ((cell r k) ×ˢ (cell r k)).filter fun ab =>
    ab.1 < ab.2 ∧ ab.1 + ab.2 ∈ cell r k

variable {r k n a b : ℕ}

/-- Equal addends cannot give a sum in their own cell, since doubling
always adds one factor. Thus ordering the pair strictly loses no sums. -/
theorem InCell.not_self_sum (hn : InCell r k n) : ¬ InCell r k (n + n) := by
  have hp := Nat.prime_of_mem_primeFactorsList hn.2.1
  have h := (hn.mul_prime Nat.prime_two hp.two_le).1
  rw [two_mul] at h
  intro hs
  have := hs.1
  omega

theorem mem_relations :
    (a, b) ∈ relations r k ↔ InCell r k (a + b) ∧ SumPair r k (a + b) a b := by
  simp only [relations, Finset.mem_filter, Finset.mem_product, mem_cell, SumPair]
  exact ⟨fun ⟨⟨ha, hb⟩, hlt, hs⟩ => ⟨hs, ha, hb, hlt, trivial⟩,
    fun ⟨hs, ha, hb, hlt, _⟩ => ⟨⟨ha, hb⟩, hlt, hs⟩⟩

end Multisets
