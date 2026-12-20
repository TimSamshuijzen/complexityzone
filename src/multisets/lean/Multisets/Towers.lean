import Multisets.Arithmetic
import Multisets.Rows
import Mathlib.Order.Interval.Finset.Nat

/-!
# The towers under the slider

The page shows the numbers up to a bound `n`. Over each cell stands a tower
of the numbers of that cell up to `n`. The heights of the towers obey a
recursion: the tower over cell `(r, k + 2)` is as high as the towers of
column `k + 1` in the rows up to `r` are together when the bound is
`n / p`, with `p` the prime of row `r`. Past the square root of `n` this
makes each row a copy of the column totals of a smaller grid. The file also
gives the height in column two, the bounds at which a tower starts and at
which it is complete, and the step of the slider.
-/

namespace Multisets

variable {n r k m : ℕ}

/-- The numbers of a cell up to `n`. -/
noncomputable def tower (n r k : ℕ) : Finset ℕ := (cell r k).filter (· ≤ n)

@[simp] theorem mem_tower : m ∈ tower n r k ↔ InCell r k m ∧ m ≤ n := by
  simp [tower]

theorem InCell.le_pow (h : InCell r k m) : m ≤ rowPrime r ^ k := by
  have he := List.prod_le_pow_card m.primeFactorsList (rowPrime r) h.2.2
  rwa [Nat.prod_primeFactorsList h.pos.ne', h.1] at he

theorem InCell.two_pow_le (h : InCell r k m) : 2 ^ k ≤ m := by
  have he := List.pow_card_le_prod m.primeFactorsList 2
    (fun x hx => (Nat.prime_of_mem_primeFactorsList hx).two_le)
  rwa [Nat.prod_primeFactorsList h.pos.ne', h.1] at he

/-- No number of a cell is below `2 ^ (k - 1)` times the row prime. -/
theorem InCell.pow_mul_le (h : InCell r (k + 1) m) : 2 ^ k * rowPrime r ≤ m := by
  obtain ⟨-, l, hlen, hl, rfl⟩ := inCell_iff.mp h
  have he := List.pow_card_le_prod l 2 (fun x hx => (hl x hx).1.two_le)
  rw [show l.length = k by omega] at he
  rw [mul_comm]
  exact Nat.mul_le_mul_left _ he

/-- The smallest number of a cell. -/
theorem pow_mul_mem (hr : 1 ≤ r) (k : ℕ) : InCell r (k + 1) (2 ^ k * rowPrime r) := by
  have hp := rowPrime_prime hr
  refine inCell_iff.mpr ⟨hp, List.replicate k 2, by simp, fun q hq => ?_, ?_⟩
  · rw [List.eq_of_mem_replicate hq]
    exact ⟨Nat.prime_two, hp.two_le⟩
  · rw [List.prod_replicate, mul_comm]

/-- The largest number of a cell. -/
theorem pow_mem (hr : 1 ≤ r) (k : ℕ) : InCell r (k + 1) (rowPrime r ^ (k + 1)) := by
  have h : InCell r 1 (rowPrime r) := by
    rw [← mem_cell, cell_col_one hr]
    exact Finset.mem_singleton_self _
  simpa using h.pow (j := k + 1) (by omega)

/-- A tower is a copy of the rows up to its own, one column to the left, cut off at
`n / p`. -/
theorem tower_eq_image (hr : 1 ≤ r) (n k : ℕ) :
    tower n r (k + 1) =
      ((smooth r k).filter (· ≤ n / rowPrime r)).image (rowPrime r * ·) := by
  have hp := rowPrime_prime hr
  ext x
  simp only [mem_tower, Finset.mem_image, Finset.mem_filter, mem_smooth]
  constructor
  · rintro ⟨hx, hle⟩
    obtain ⟨-, y, hy, rfl⟩ := cell_product.mp hx
    exact ⟨y, ⟨hy, (Nat.le_div_iff_mul_le hp.pos).mpr (by rwa [mul_comm])⟩, rfl⟩
  · rintro ⟨y, ⟨hy, hle⟩, rfl⟩
    refine ⟨cell_product.mpr ⟨hp, y, hy, rfl⟩, ?_⟩
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le hp.pos).mp hle

/-- The recursion of the heights: the tower over cell `(r, k + 2)` holds as many
numbers as the towers of column `k + 1` in the rows up to `r` hold together when the
bound is `n / p`. -/
theorem tower_card_sum (hr : 1 ≤ r) (n k : ℕ) :
    (tower n r (k + 2)).card =
      ∑ s ∈ Finset.Icc 1 r, (tower (n / rowPrime r) s (k + 1)).card := by
  rw [tower_eq_image hr, Finset.card_image_of_injective _ (mul_rowPrime_injective hr),
    smooth_eq_biUnion (by omega), Finset.filter_biUnion, Finset.card_biUnion]
  · rfl
  · intro s _ t _ hst
    exact Finset.disjoint_filter_filter (cell_disjoint (fun h => hst (Prod.mk.inj h).1))

/-- Past the square root of `n` a row repeats the column totals of a smaller grid:
the tower over cell `(r, k + 1)` holds as many numbers as there are numbers up to
`n / p` with `k` prime factors. -/
theorem tower_card_tail (hr : 1 ≤ r) (hn : n < rowPrime r ^ 2) (k : ℕ) :
    (tower n r (k + 1)).card =
      ((Finset.Icc 1 (n / rowPrime r)).filter
        (fun m => m.primeFactorsList.length = k)).card := by
  have hp := rowPrime_prime hr
  have hlt : n / rowPrime r < rowPrime r := by
    rw [Nat.div_lt_iff_lt_mul hp.pos, ← pow_two]
    exact hn
  rw [tower_eq_image hr, Finset.card_image_of_injective _ (mul_rowPrime_injective hr)]
  congr 1
  ext m
  simp only [Finset.mem_filter, mem_smooth, Finset.mem_Icc, primeProduct_iff]
  constructor
  · rintro ⟨⟨h0, hlen, -⟩, hle⟩
    exact ⟨⟨Nat.one_le_iff_ne_zero.mpr h0, hle⟩, hlen⟩
  · rintro ⟨⟨h1, hle⟩, hlen⟩
    exact ⟨⟨by omega, hlen, fun q hq =>
      ((Nat.le_of_mem_primeFactorsList hq).trans hle).trans hlt.le⟩, hle⟩

theorem primeProduct_one_iff {p x : ℕ} : PrimeProduct p 1 x ↔ x.Prime ∧ x ≤ p := by
  constructor
  · rintro ⟨l, hl, hq, rfl⟩
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hl
    simpa using hq a (by simp)
  · rintro ⟨hx, hle⟩
    exact ⟨[x], rfl, by simpa using ⟨hx, hle⟩, by simp⟩

/-- In column two the tower of row `r` holds `r` numbers, or as many as there are
primes up to `n / p` if that is less. -/
theorem tower_card_two (hr : 1 ≤ r) (n : ℕ) :
    (tower n r 2).card = min r (Nat.primeCounting (n / rowPrime r)) := by
  have hset : (smooth r 1).filter (· ≤ n / rowPrime r) =
      (Finset.range (min (rowPrime r) (n / rowPrime r) + 1)).filter Nat.Prime := by
    ext x
    simp only [Finset.mem_filter, mem_smooth, Finset.mem_range, Nat.lt_succ_iff, le_min_iff,
      primeProduct_one_iff]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h2, h3⟩, h1⟩, fun ⟨⟨h2, h3⟩, h1⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
  rw [tower_eq_image hr, Finset.card_image_of_injective _ (mul_rowPrime_injective hr), hset,
    ← Nat.count_eq_card_filter_range]
  show Nat.primeCounting (min (rowPrime r) (n / rowPrime r)) = _
  rw [Nat.monotone_primeCounting.map_min, primeCounting_rowPrime hr]

/-- A tower is complete from the `k`th power of the row prime on. -/
theorem tower_eq_cell_iff (hr : 1 ≤ r) (n k : ℕ) :
    tower n r (k + 1) = cell r (k + 1) ↔ rowPrime r ^ (k + 1) ≤ n := by
  constructor
  · intro h
    have hmem : rowPrime r ^ (k + 1) ∈ tower n r (k + 1) := by
      rw [h]
      exact mem_cell.mpr (pow_mem hr k)
    exact (mem_tower.mp hmem).2
  · intro h
    exact Finset.filter_true_of_mem (fun x hx => (mem_cell.mp hx).le_pow.trans h)

/-- A tower is empty until `2 ^ (k - 1)` times the row prime. -/
theorem tower_eq_empty_iff (hr : 1 ≤ r) (n k : ℕ) :
    tower n r (k + 1) = ∅ ↔ n < 2 ^ k * rowPrime r := by
  constructor
  · intro h
    by_contra hle
    have hmem : 2 ^ k * rowPrime r ∈ tower n r (k + 1) :=
      mem_tower.mpr ⟨pow_mul_mem hr k, not_lt.mp hle⟩
    rw [h] at hmem
    exact Finset.not_mem_empty _ hmem
  · intro h
    exact Finset.filter_eq_empty_iff.mpr
      (fun x hx hle => absurd ((mem_cell.mp hx).pow_mul_le.trans hle) (not_le.mpr h))

/-- One step of the slider puts one number on the tower of its cell … -/
theorem tower_succ_of_mem (h : InCell r k (n + 1)) :
    tower (n + 1) r k = insert (n + 1) (tower n r k) := by
  ext x
  simp only [mem_tower, Finset.mem_insert]
  constructor
  · rintro ⟨hx, hle⟩
    rcases hle.eq_or_lt with he | hlt
    · exact Or.inl he
    · exact Or.inr ⟨hx, Nat.lt_succ_iff.mp hlt⟩
  · rintro (rfl | ⟨hx, hle⟩)
    · exact ⟨h, le_rfl⟩
    · exact ⟨hx, hle.trans (Nat.le_succ n)⟩

/-- … and leaves every other tower as it is. -/
theorem tower_succ_of_not_mem (h : ¬ InCell r k (n + 1)) : tower (n + 1) r k = tower n r k := by
  ext x
  simp only [mem_tower]
  constructor
  · rintro ⟨hx, hle⟩
    rcases hle.eq_or_lt with he | hlt
    · exact absurd (he ▸ hx) h
    · exact ⟨hx, Nat.lt_succ_iff.mp hlt⟩
  · rintro ⟨hx, hle⟩
    exact ⟨hx, hle.trans (Nat.le_succ n)⟩

/-- The towers hold the numbers from 2 to `n`, each once. -/
theorem tower_card_total (n : ℕ) :
    ∑ r ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1), (tower n r k).card = n - 1 := by
  have hdisj : ((Finset.range (n + 1) ×ˢ Finset.range (n + 1) : Finset (ℕ × ℕ)) :
      Set (ℕ × ℕ)).PairwiseDisjoint (fun p => tower n p.1 p.2) := by
    intro p _ q _ hpq
    exact Finset.disjoint_filter_filter (cell_disjoint hpq)
  have hunion : (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).biUnion
      (fun p => tower n p.1 p.2) = Finset.Icc 2 n := by
    ext m
    simp only [Finset.mem_biUnion, Finset.mem_product, Finset.mem_range, mem_tower,
      Finset.mem_Icc, Prod.exists]
    constructor
    · rintro ⟨r, k, -, hm, hle⟩
      have h2 := hm.two_pow_le
      have hk := hm.col_pos
      have h3 : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
      exact ⟨by omega, hle⟩
    · rintro ⟨h2, hle⟩
      obtain ⟨r, k, hm⟩ := exists_cell h2
      have hr := lt_rowPrime r
      have hp := Nat.le_of_dvd (by omega) hm.rowPrime_dvd
      have hk := hm.two_pow_le
      have hk' := Nat.lt_two_pow_self (n := k)
      exact ⟨r, k, ⟨by omega, by omega⟩, hm, hle⟩
  rw [← Finset.sum_product', ← Finset.card_biUnion hdisj, hunion, Nat.card_Icc]
  omega

end Multisets
