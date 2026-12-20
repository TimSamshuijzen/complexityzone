import Multisets.Smooth
import Mathlib.Algebra.Order.Monoid.Unbundled.MinMax

/-!
# Multiplying and dividing in the grid

The two coordinates of a number behave differently under multiplication:
the rows take the maximum and the columns add. A row is therefore closed
under products, greatest common divisors and least common multiples, and
every divisor of an entry lies in an earlier or the same row and column.
-/

namespace Multisets

variable {r s k l a b d n : ℕ}

/-- Multiplying two entries: the rows take the maximum, the columns add. -/
theorem InCell.mul (ha : InCell r k a) (hb : InCell s l b) :
    InCell (max r s) (k + l) (a * b) := by
  have hperm := Nat.perm_primeFactorsList_mul ha.pos.ne' hb.pos.ne'
  have hmax : rowPrime (max r s) = max (rowPrime r) (rowPrime s) := rowPrime_mono.map_max
  refine ⟨?_, ?_, ?_⟩
  · rw [hperm.length_eq, List.length_append, ha.1, hb.1]
  · rw [hperm.mem_iff, List.mem_append, hmax]
    rcases le_total (rowPrime r) (rowPrime s) with h | h
    · right
      rw [max_eq_right h]
      exact hb.2.1
    · left
      rw [max_eq_left h]
      exact ha.2.1
  · intro q hq
    rw [hmax]
    rcases List.mem_append.mp (hperm.mem_iff.mp hq) with h | h
    · exact (ha.2.2 q h).trans (le_max_left _ _)
    · exact (hb.2.2 q h).trans (le_max_right _ _)

/-- A power stays in its row and multiplies the column. -/
theorem InCell.pow (ha : InCell r k a) {j : ℕ} (hj : 1 ≤ j) : InCell r (k * j) (a ^ j) := by
  induction j, hj using Nat.le_induction with
  | base => simpa using ha
  | succ j _ ih =>
    have h := ih.mul ha
    rwa [max_self, ← mul_add_one, ← pow_succ] at h

/-- The factors of an entry: one of them is in the row of the entry, and the
columns of the two add up to its column. -/
theorem InCell.split (hn : InCell r k (a * b)) (ha : a ≠ 1) (hb : b ≠ 1) :
    ∃ s i t j, InCell s i a ∧ InCell t j b ∧ max s t = r ∧ i + j = k := by
  have h0 := hn.pos.ne'
  have ha0 : a ≠ 0 := fun h => h0 (by rw [h, zero_mul])
  have hb0 : b ≠ 0 := fun h => h0 (by rw [h, mul_zero])
  obtain ⟨s, i, hs⟩ := exists_cell (n := a) (by omega)
  obtain ⟨t, j, ht⟩ := exists_cell (n := b) (by omega)
  obtain ⟨h1, h2⟩ := (hs.mul ht).unique hn
  exact ⟨s, i, t, j, hs, ht, h1, h2⟩

/-- A divisor other than 1 lies in an earlier or the same row and column. -/
theorem InCell.of_dvd (hn : InCell r k n) (hd : d ∣ n) (h1 : d ≠ 1) :
    ∃ s j, s ≤ r ∧ j ≤ k ∧ InCell s j d := by
  obtain ⟨e, rfl⟩ := hd
  have h0 := hn.pos.ne'
  have hd0 : d ≠ 0 := fun h => h0 (by rw [h, zero_mul])
  have he0 : e ≠ 0 := fun h => h0 (by rw [h, mul_zero])
  obtain ⟨s, j, hs⟩ := exists_cell (n := d) (by omega)
  have hperm := Nat.perm_primeFactorsList_mul hd0 he0
  have hlen := hperm.length_eq
  rw [List.length_append, hn.1, hs.1] at hlen
  exact ⟨s, j, rowPrime_strictMono.le_iff_le.mp
    (hn.2.2 _ (hperm.mem_iff.mpr (List.mem_append_left _ hs.2.1))), by omega, hs⟩

/-- The greatest common divisor and the least common multiple of two entries of a
row lie in that row. Their columns add up to the columns of the two entries. -/
theorem InCell.gcd_lcm (ha : InCell r k a) (hb : InCell r l b) :
    ∃ i j, InCell r i (Nat.gcd a b) ∧ InCell r j (Nat.lcm a b) ∧ i + j = k + l := by
  obtain ⟨ha0, -, hp, hda, hmaxa⟩ := inCell_iff_dvd.mp ha
  obtain ⟨hb0, -, -, hdb, hmaxb⟩ := inCell_iff_dvd.mp hb
  have hg0 : Nat.gcd a b ≠ 0 := Nat.gcd_ne_zero_left ha0
  have hl0 : Nat.lcm a b ≠ 0 := Nat.lcm_ne_zero ha0 hb0
  have hg : InCell r (Nat.gcd a b).primeFactorsList.length (Nat.gcd a b) :=
    inCell_iff_dvd.mpr ⟨hg0, rfl, hp, Nat.dvd_gcd hda hdb,
      fun q hq hd => hmaxa q hq (hd.trans (Nat.gcd_dvd_left a b))⟩
  have hmaxl : ∀ q, q.Prime → q ∣ Nat.lcm a b → q ≤ rowPrime r := by
    intro q hq hd
    rcases hq.dvd_mul.mp (hd.trans (Nat.lcm_dvd_mul a b)) with h | h
    · exact hmaxa q hq h
    · exact hmaxb q hq h
  have hl : InCell r (Nat.lcm a b).primeFactorsList.length (Nat.lcm a b) :=
    inCell_iff_dvd.mpr ⟨hl0, rfl, hp, hda.trans (Nat.dvd_lcm_left a b), hmaxl⟩
  refine ⟨_, _, hg, hl, ?_⟩
  have h1 := (Nat.perm_primeFactorsList_mul hg0 hl0).length_eq
  have h2 := (Nat.perm_primeFactorsList_mul ha0 hb0).length_eq
  rw [Nat.gcd_mul_lcm, List.length_append] at h1
  rw [List.length_append, ha.1, hb.1] at h2
  omega

end Multisets
