import Multisets.Population
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.PrimeFin

/-!
# The first rows of a column

`smooth r k` holds the numbers with exactly `k` prime factors, none above
the prime of row `r`. From column one on, these are the entries of column `k`
in rows 1 to `r`. A cell is a copy of the set one column to its left,
multiplied by the row prime. The set itself splits into the same set for
the rows before and the cell of its last row. The later files count,
add and multiply along this split.
-/

namespace Multisets

variable {r s k l n x : ℕ}

theorem rowPrime_strictMono : StrictMono rowPrime :=
  strictMono_nat_of_lt_succ rowPrime_lt_succ

theorem rowPrime_injective : Function.Injective rowPrime :=
  rowPrime_strictMono.injective

/-- The prime of a row exceeds the row number. -/
theorem lt_rowPrime (r : ℕ) : r < rowPrime r := by
  induction r with
  | zero => simp [rowPrime]
  | succ r ih => exact lt_of_le_of_lt (Nat.succ_le_of_lt ih) (rowPrime_lt_succ r)

/-- Every prime labels a row. -/
theorem exists_row {q : ℕ} (hq : q.Prime) : ∃ r, 1 ≤ r ∧ rowPrime r = q :=
  ⟨Nat.count Nat.Prime q + 1, by omega, Nat.nth_count hq⟩

theorem InCell.prime (h : InCell r k n) : (rowPrime r).Prime :=
  Nat.prime_of_mem_primeFactorsList h.2.1

theorem InCell.rowPrime_dvd (h : InCell r k n) : rowPrime r ∣ n :=
  Nat.dvd_of_mem_primeFactorsList h.2.1

theorem InCell.row_pos (h : InCell r k n) : 1 ≤ r := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact absurd h.prime Nat.not_prime_one
  · exact hr

theorem InCell.col_pos (h : InCell r k n) : 1 ≤ k := by
  have hpos := List.length_pos_of_mem h.2.1
  rwa [h.1] at hpos

/-- Membership of a cell in terms of divisors. -/
theorem inCell_iff_dvd : InCell r k n ↔ n ≠ 0 ∧ n.primeFactorsList.length = k ∧
    (rowPrime r).Prime ∧ rowPrime r ∣ n ∧ ∀ q, q.Prime → q ∣ n → q ≤ rowPrime r := by
  constructor
  · intro h
    have hn := h.pos.ne'
    exact ⟨hn, h.1, h.prime, h.rowPrime_dvd,
      fun q hq hd => h.2.2 q ((Nat.mem_primeFactorsList hn).mpr ⟨hq, hd⟩)⟩
  · rintro ⟨hn, hlen, hp, hd, hmax⟩
    exact ⟨hlen, (Nat.mem_primeFactorsList hn).mpr ⟨hp, hd⟩, fun q hq =>
      hmax q (Nat.prime_of_mem_primeFactorsList hq) (Nat.dvd_of_mem_primeFactorsList hq)⟩

/-- A number lies in at most one cell. -/
theorem InCell.unique (h : InCell r k n) (h' : InCell s l n) : r = s ∧ k = l :=
  ⟨rowPrime_injective (le_antisymm (h'.2.2 _ h.2.1) (h.2.2 _ h'.2.1)), h.1.symm.trans h'.1⟩

/-- Every number from 2 on lies in a cell: its row is that of its largest prime factor. -/
theorem exists_cell (hn : 2 ≤ n) : ∃ r k, InCell r k n := by
  have hne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  have hmem := Finset.max'_mem _ hne
  obtain ⟨r, -, hr⟩ := exists_row (Nat.prime_of_mem_primeFactors hmem)
  refine ⟨r, n.primeFactorsList.length, rfl, ?_, ?_⟩
  · rw [hr]
    exact List.mem_toFinset.mp hmem
  · intro q hq
    rw [hr]
    exact Finset.le_max' _ _ (List.mem_toFinset.mpr hq)

/-- Products of `k` primes up to `p`, read off the list of prime factors. -/
theorem primeProduct_iff {p : ℕ} : PrimeProduct p k n ↔
    n ≠ 0 ∧ n.primeFactorsList.length = k ∧ ∀ q ∈ n.primeFactorsList, q ≤ p := by
  constructor
  · rintro ⟨l, rfl, hl, rfl⟩
    have hperm := Nat.primeFactorsList_unique (l := l) rfl (fun q hq => (hl q hq).1)
    have hpos : PrimeProduct p l.length l.prod := ⟨l, rfl, hl, rfl⟩
    exact ⟨hpos.pos.ne', hperm.length_eq.symm, fun q hq => (hl q (hperm.mem_iff.mpr hq)).2⟩
  · rintro ⟨hn, hlen, hmax⟩
    exact ⟨n.primeFactorsList, hlen, fun q hq =>
      ⟨Nat.prime_of_mem_primeFactorsList hq, hmax q hq⟩, (Nat.prod_primeFactorsList hn).symm⟩

theorem PrimeProduct.mono {p p' : ℕ} (h : PrimeProduct p k n) (hle : p ≤ p') :
    PrimeProduct p' k n := by
  obtain ⟨l, hl, hq, rfl⟩ := h
  exact ⟨l, hl, fun q h => ⟨(hq q h).1, (hq q h).2.trans hle⟩, rfl⟩

/-- Without the prime of row `r + 1` only the primes of the rows before are left. -/
theorem PrimeProduct.of_not_dvd (h : PrimeProduct (rowPrime (r + 1)) k n)
    (hd : ¬ rowPrime (r + 1) ∣ n) : PrimeProduct (rowPrime r) k n := by
  obtain ⟨l, hl, hq, rfl⟩ := h
  refine ⟨l, hl, fun q h => ⟨(hq q h).1, row_gap (hq q h).1 ?_⟩, rfl⟩
  exact lt_of_le_of_ne (hq q h).2 (fun he => hd (he ▸ List.dvd_prod h))

/-- The prime of a later row divides nothing in the rows before it. -/
theorem PrimeProduct.not_dvd (h : PrimeProduct (rowPrime r) k n) (hrs : r < s) :
    ¬ rowPrime s ∣ n := fun hd =>
  not_lt_of_ge (h.factor (rowPrime_prime (by omega)) hd).1 (rowPrime_strictMono hrs)

open scoped Classical in
/-- The numbers with exactly `k` prime factors, none above the prime of row `r`. -/
noncomputable def smooth (r k : ℕ) : Finset ℕ :=
  (Finset.range (rowPrime r ^ k + 1)).filter (PrimeProduct (rowPrime r) k)

@[simp] theorem mem_smooth : n ∈ smooth r k ↔ PrimeProduct (rowPrime r) k n := by
  classical
  rw [smooth, Finset.mem_filter, Finset.mem_range]
  refine and_iff_right_of_imp ?_
  rintro ⟨l, rfl, hl, rfl⟩
  exact Nat.lt_succ_of_le (l.prod_le_pow_card _ (fun x hx => (hl x hx).2))

/-- Before column one there is only the empty product. -/
@[simp] theorem smooth_zero (r : ℕ) : smooth r 0 = {1} := by
  ext x
  simp [PrimeProduct]

/-- Before row one there are no primes to multiply. -/
@[simp] theorem smooth_row_zero (k : ℕ) : smooth 0 (k + 1) = ∅ := by
  ext x
  simp only [mem_smooth, PrimeProduct]
  simp
  intro l hlen hl
  cases l with
  | nil => simp at hlen
  | cons a l =>
    have ha := hl a List.mem_cons_self
    exact False.elim (not_lt_of_ge (show a ≤ 1 from ha.2) ha.1.one_lt)

theorem mul_rowPrime_injective (hr : 1 ≤ r) : Function.Injective (rowPrime r * ·) :=
  fun _ _ h => Nat.mul_left_cancel (rowPrime_prime hr).pos h

/-- A cell is a copy of the set one column to its left, multiplied by the row prime. -/
theorem cell_eq_image (hr : 1 ≤ r) (k : ℕ) :
    cell r (k + 1) = (smooth r k).image (rowPrime r * ·) := by
  have hp := rowPrime_prime hr
  ext x
  simp only [mem_cell, cell_product, hp, true_and, Finset.mem_image, mem_smooth]
  simp only [eq_comm]

theorem cell_card_smooth (hr : 1 ≤ r) (k : ℕ) : (cell r (k + 1)).card = (smooth r k).card := by
  rw [cell_eq_image hr, Finset.card_image_of_injective _ (mul_rowPrime_injective hr)]

/-- The rows up to `r + 1` are the rows up to `r` and one more cell. -/
theorem smooth_succ (r k : ℕ) :
    smooth (r + 1) (k + 1) = smooth r (k + 1) ∪ cell (r + 1) (k + 1) := by
  have hp := rowPrime_prime (r := r + 1) (by omega)
  ext x
  rw [Finset.mem_union, mem_smooth, mem_smooth, mem_cell, cell_product]
  constructor
  · intro hx
    by_cases hd : rowPrime (r + 1) ∣ x
    · right
      exact ⟨hp, (hx.factor hp hd).2⟩
    · left
      exact hx.of_not_dvd hd
  · rintro (hx | ⟨_, y, hy, rfl⟩)
    · exact hx.mono (rowPrime_mono (Nat.le_succ r))
    · exact hy.cons hp le_rfl

/-- A later row prime divides nothing in the rows before it. -/
theorem smooth_disjoint (hrs : r < s) (k l : ℕ) : Disjoint (smooth r k) (cell s l) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  have h := (mem_cell.mp hy).2.1
  exact not_lt_of_ge ((primeProduct_iff.mp (mem_smooth.mp hx)).2.2 _ h)
    (rowPrime_strictMono hrs)

/-- Summing over the rows up to `r + 1`: the rows before, and the cell of row `r + 1`
as a copy of the column to its left. -/
theorem sum_smooth_succ {M : Type*} [AddCommMonoid M] (f : ℕ → M) (r k : ℕ) :
    ∑ n ∈ smooth (r + 1) (k + 1), f n =
      ∑ n ∈ smooth r (k + 1), f n + ∑ n ∈ smooth (r + 1) k, f (rowPrime (r + 1) * n) := by
  rw [smooth_succ, Finset.sum_union (smooth_disjoint (Nat.lt_succ_self r) _ _),
    cell_eq_image (by omega),
    Finset.sum_image (fun _ _ _ _ h => mul_rowPrime_injective (by omega) h)]

theorem prod_smooth_succ {M : Type*} [CommMonoid M] (f : ℕ → M) (r k : ℕ) :
    ∏ n ∈ smooth (r + 1) (k + 1), f n =
      (∏ n ∈ smooth r (k + 1), f n) * ∏ n ∈ smooth (r + 1) k, f (rowPrime (r + 1) * n) := by
  rw [smooth_succ, Finset.prod_union (smooth_disjoint (Nat.lt_succ_self r) _ _),
    cell_eq_image (by omega),
    Finset.prod_image (fun _ _ _ _ h => mul_rowPrime_injective (by omega) h)]

theorem smooth_card_succ (r k : ℕ) :
    (smooth (r + 1) (k + 1)).card = (smooth r (k + 1)).card + (smooth (r + 1) k).card := by
  simp only [Finset.card_eq_sum_ones]
  exact sum_smooth_succ (fun _ => 1) r k

/-- Combinations with repetition: `k` primes chosen from the first `r`. -/
theorem smooth_card (r k : ℕ) : (smooth r k).card = Nat.multichoose r k := by
  induction r generalizing k with
  | zero =>
    cases k with
    | zero => simp [Nat.multichoose]
    | succ k => simp [Nat.multichoose]
  | succ r ih =>
    induction k with
    | zero => simp [Nat.multichoose]
    | succ k hk => rw [smooth_card_succ, ih, hk, Nat.multichoose_succ_succ]

/-- From column one on, the set is the part of the column in rows 1 to `r`. -/
theorem mem_smooth_iff (hk : 1 ≤ k) : n ∈ smooth r k ↔ ∃ s, 1 ≤ s ∧ s ≤ r ∧ InCell s k n := by
  rw [mem_smooth, primeProduct_iff]
  constructor
  · rintro ⟨hn, hlen, hmax⟩
    have h2 : 2 ≤ n := by
      rcases Nat.lt_or_ge n 2 with h | h
      · have h1 : n = 1 := by omega
        rw [h1, Nat.primeFactorsList_one, List.length_nil] at hlen
        omega
      · exact h
    obtain ⟨s, j, hs⟩ := exists_cell h2
    have hj : j = k := hs.1.symm.trans hlen
    exact ⟨s, hs.row_pos, rowPrime_strictMono.le_iff_le.mp (hmax _ hs.2.1), hj ▸ hs⟩
  · rintro ⟨s, -, hsr, hs⟩
    exact ⟨hs.pos.ne', hs.1, fun q hq => (hs.2.2 q hq).trans (rowPrime_mono hsr)⟩

theorem smooth_eq_biUnion (hk : 1 ≤ k) (r : ℕ) :
    smooth r k = (Finset.Icc 1 r).biUnion (cell · k) := by
  ext x
  simp only [mem_smooth_iff hk, Finset.mem_biUnion, Finset.mem_Icc, mem_cell]
  exact ⟨fun ⟨s, h1, h2, h⟩ => ⟨s, ⟨h1, h2⟩, h⟩, fun ⟨s, ⟨h1, h2⟩, h⟩ => ⟨s, h1, h2, h⟩⟩

@[simp] theorem cell_row_zero (k : ℕ) : cell 0 k = ∅ := by
  ext x
  simp only [mem_cell, Finset.not_mem_empty, iff_false]
  exact fun h => absurd h.row_pos (by omega)

@[simp] theorem cell_col_zero (r : ℕ) : cell r 0 = ∅ := by
  ext x
  simp only [mem_cell, Finset.not_mem_empty, iff_false]
  exact fun h => absurd h.col_pos (by omega)

/-- The populations in the form that the later files use. -/
theorem cell_card_succ (r k : ℕ) : (cell (r + 1) (k + 1)).card = (r + k).choose k := by
  rw [cell_card (by omega) (by omega)]
  congr 1
  omega

/-- Pascal's rule, the first column included. -/
theorem cell_card_add (r k : ℕ) :
    (cell (r + 2) (k + 1)).card = (cell (r + 1) (k + 1)).card + (cell (r + 2) k).card := by
  cases k with
  | zero => simp [cell_card_succ]
  | succ k => exact cell_card_pascal (by omega) (by omega)

/-- Row one holds the powers of two. -/
theorem smooth_one (k : ℕ) : smooth 1 k = {2 ^ k} := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [smooth_succ, smooth_row_zero, Finset.empty_union, cell_eq_image le_rfl, ih,
      Finset.image_singleton, rowPrime_one, pow_succ']

theorem cell_row_one (k : ℕ) : cell 1 (k + 1) = {2 ^ (k + 1)} := by
  rw [cell_eq_image le_rfl, smooth_one, Finset.image_singleton, rowPrime_one, pow_succ']

/-- Column one holds the primes. -/
theorem cell_col_one (hr : 1 ≤ r) : cell r 1 = {rowPrime r} := by
  rw [cell_eq_image hr, smooth_zero, Finset.image_singleton, mul_one]

/-- Different cells share no number. -/
theorem cell_disjoint (h : (r, k) ≠ (s, l)) : Disjoint (cell r k) (cell s l) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  obtain ⟨h1, h2⟩ := (mem_cell.mp hx).unique (mem_cell.mp hy)
  exact h (by rw [h1, h2])

end Multisets
