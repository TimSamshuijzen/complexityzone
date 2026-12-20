import Multisets.Smooth
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Nat.Even

/-!
# Numbers as multisets of rows

Every number from 2 on is a multiset of rows: one row for each prime factor,
as often as the prime divides the number. The size of the multiset is the
column of the number and its largest element is the row, so a cell holds the
multisets of a given size with a given largest element. Numbers multiply as
their multisets add. Adding one to every element replaces each prime factor
by the next prime. This moves the whole grid one row back, onto its odd
numbers: the odd numbers of a row are a copy of the row before it.
-/

namespace Multisets

variable {r k n a b : ℕ} {s t : Multiset ℕ}

/-- The prime of row `r` is the `r`th prime. -/
theorem primeCounting_rowPrime (hr : 1 ≤ r) : Nat.primeCounting (rowPrime r) = r := by
  obtain ⟨i, rfl⟩ : ∃ i, r = i + 1 := ⟨r - 1, by omega⟩
  show Nat.count Nat.Prime (Nat.nth Nat.Prime i + 1) = i + 1
  rw [Nat.count_succ, Nat.count_nth_of_infinite Nat.infinite_setOf_prime,
    if_pos (Nat.prime_nth_prime i)]

theorem rowPrime_primeCounting {q : ℕ} (hq : q.Prime) : rowPrime (Nat.primeCounting q) = q := by
  obtain ⟨i, hi, rfl⟩ := exists_row hq
  rw [primeCounting_rowPrime hi]

/-- The number of a multiset of rows: the product of the primes of these rows. -/
noncomputable def ofRows (s : Multiset ℕ) : ℕ := (s.map rowPrime).prod

@[simp] theorem ofRows_zero : ofRows 0 = 1 := by simp [ofRows]

@[simp] theorem ofRows_cons (i : ℕ) (s : Multiset ℕ) :
    ofRows (i ::ₘ s) = rowPrime i * ofRows s := by
  simp [ofRows]

@[simp] theorem ofRows_singleton (i : ℕ) : ofRows {i} = rowPrime i := by simp [ofRows]

/-- Numbers multiply as their multisets add. -/
theorem ofRows_add (s t : Multiset ℕ) : ofRows (s + t) = ofRows s * ofRows t := by
  simp [ofRows]

theorem ofRows_pos (s : Multiset ℕ) : 0 < ofRows s := by
  induction s using Multiset.induction with
  | empty => simp
  | cons i s ih =>
    rw [ofRows_cons]
    exact Nat.mul_pos (Nat.zero_lt_of_lt (lt_rowPrime i)) ih

/-- The rows of the prime factors of a number, each as often as the prime divides it. -/
noncomputable def rows (n : ℕ) : Multiset ℕ :=
  (n.primeFactorsList : Multiset ℕ).map Nat.primeCounting

/-- The size of the multiset is the number of prime factors. -/
theorem card_rows (n : ℕ) : Multiset.card (rows n) = n.primeFactorsList.length := by
  simp [rows]

theorem mem_rows {i : ℕ} : i ∈ rows n ↔ 1 ≤ i ∧ rowPrime i ∈ n.primeFactorsList := by
  simp only [rows, Multiset.mem_map, Multiset.mem_coe]
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨j, hj, rfl⟩ := exists_row (Nat.prime_of_mem_primeFactorsList hq)
    rw [primeCounting_rowPrime hj]
    exact ⟨hj, hq⟩
  · rintro ⟨hi, hq⟩
    exact ⟨rowPrime i, hq, primeCounting_rowPrime hi⟩

theorem one_le_of_mem_rows {i : ℕ} (h : i ∈ rows n) : 1 ≤ i := (mem_rows.mp h).1

/-- A number is the number of its multiset. -/
theorem ofRows_rows (hn : n ≠ 0) : ofRows (rows n) = n := by
  have h : Multiset.map (rowPrime ∘ Nat.primeCounting) (n.primeFactorsList : Multiset ℕ) =
      (n.primeFactorsList : Multiset ℕ) := by
    conv_rhs => rw [← Multiset.map_id (n.primeFactorsList : Multiset ℕ)]
    exact Multiset.map_congr rfl (fun q hq =>
      rowPrime_primeCounting (Nat.prime_of_mem_primeFactorsList (Multiset.mem_coe.mp hq)))
  unfold ofRows rows
  rw [Multiset.map_map, h, Multiset.prod_coe, Nat.prod_primeFactorsList hn]

/-- The prime factors of the number of a multiset are the primes of its rows. -/
theorem primeFactorsList_ofRows (hs : ∀ i ∈ s, 1 ≤ i) :
    ((ofRows s).primeFactorsList : Multiset ℕ) = s.map rowPrime := by
  obtain ⟨l, rfl⟩ : ∃ l : List ℕ, (l : Multiset ℕ) = s := ⟨s.toList, s.coe_toList⟩
  have hprime : ∀ p ∈ l.map rowPrime, p.Prime := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
    exact rowPrime_prime (hs i (Multiset.mem_coe.mpr hi))
  have hperm := Nat.primeFactorsList_unique (n := (l.map rowPrime).prod) rfl hprime
  simp only [ofRows, Multiset.map_coe, Multiset.prod_coe]
  exact Multiset.coe_eq_coe.mpr hperm.symm

/-- A multiset of rows is the multiset of its number. -/
theorem rows_ofRows (hs : ∀ i ∈ s, 1 ≤ i) : rows (ofRows s) = s := by
  unfold rows
  rw [primeFactorsList_ofRows hs, Multiset.map_map]
  conv_rhs => rw [← Multiset.map_id s]
  exact Multiset.map_congr rfl (fun i hi => primeCounting_rowPrime (hs i hi))

/-- Different multisets of rows give different numbers. -/
theorem ofRows_inj (hs : ∀ i ∈ s, 1 ≤ i) (ht : ∀ i ∈ t, 1 ≤ i) (h : ofRows s = ofRows t) :
    s = t :=
  calc s = rows (ofRows s) := (rows_ofRows hs).symm
    _ = rows (ofRows t) := by rw [h]
    _ = t := rows_ofRows ht

/-- The multiset of a product is the sum of the multisets. -/
theorem rows_mul (ha : a ≠ 0) (hb : b ≠ 0) : rows (a * b) = rows a + rows b := by
  unfold rows
  rw [← Multiset.map_add, Multiset.coe_add]
  congr 1
  exact Multiset.coe_eq_coe.mpr (Nat.perm_primeFactorsList_mul ha hb)

theorem rows_rowPrime (hr : 1 ≤ r) : rows (rowPrime r) = {r} := by
  unfold rows
  rw [Nat.primeFactorsList_prime (rowPrime_prime hr)]
  simp [primeCounting_rowPrime hr]

/-- The column of a number is the size of its multiset and the row is the largest
element. -/
theorem inCell_iff_rows :
    InCell r k n ↔ Multiset.card (rows n) = k ∧ r ∈ rows n ∧ ∀ i ∈ rows n, i ≤ r := by
  constructor
  · intro h
    refine ⟨(card_rows n).trans h.1, mem_rows.mpr ⟨h.row_pos, h.2.1⟩, fun i hi => ?_⟩
    exact rowPrime_strictMono.le_iff_le.mp (h.2.2 _ (mem_rows.mp hi).2)
  · rintro ⟨hk, hr, hmax⟩
    refine ⟨(card_rows n).symm.trans hk, (mem_rows.mp hr).2, fun q hq => ?_⟩
    obtain ⟨j, hj, rfl⟩ := exists_row (Nat.prime_of_mem_primeFactorsList hq)
    exact rowPrime_mono (hmax j (mem_rows.mpr ⟨hj, hq⟩))

/-- A cell holds the numbers of the multisets of `k` rows that contain row `r` and
no row behind it. -/
theorem inCell_iff_ofRows : InCell r k n ↔ ∃ s : Multiset ℕ,
    Multiset.card s = k ∧ r ∈ s ∧ (∀ i ∈ s, 1 ≤ i ∧ i ≤ r) ∧ ofRows s = n := by
  constructor
  · intro h
    obtain ⟨hk, hr, hmax⟩ := inCell_iff_rows.mp h
    exact ⟨rows n, hk, hr, fun i hi => ⟨one_le_of_mem_rows hi, hmax i hi⟩,
      ofRows_rows h.pos.ne'⟩
  · rintro ⟨s, hk, hr, hs, rfl⟩
    rw [inCell_iff_rows, rows_ofRows (fun i hi => (hs i hi).1)]
    exact ⟨hk, hr, fun i hi => (hs i hi).2⟩

/-- Replace each prime factor by the next prime. -/
noncomputable def shift (n : ℕ) : ℕ := ofRows ((rows n).map (· + 1))

theorem rows_shift (n : ℕ) : rows (shift n) = (rows n).map (· + 1) := by
  apply rows_ofRows
  intro i hi
  obtain ⟨j, -, hj⟩ := Multiset.mem_map.mp hi
  have hj' : j + 1 = i := hj
  omega

theorem shift_pos (n : ℕ) : 0 < shift n := ofRows_pos _

theorem shift_mul (ha : a ≠ 0) (hb : b ≠ 0) : shift (a * b) = shift a * shift b := by
  simp only [shift, rows_mul ha hb, Multiset.map_add, ofRows_add]

theorem shift_rowPrime (hr : 1 ≤ r) : shift (rowPrime r) = rowPrime (r + 1) := by
  simp [shift, rows_rowPrime hr]

/-- The shift moves a number one row back and keeps its column. -/
theorem InCell.shift (h : InCell r k n) : InCell (r + 1) k (Multisets.shift n) := by
  obtain ⟨hk, hr, hmax⟩ := inCell_iff_rows.mp h
  rw [inCell_iff_rows, rows_shift]
  refine ⟨by rw [Multiset.card_map]; exact hk, Multiset.mem_map.mpr ⟨r, hr, rfl⟩,
    fun i hi => ?_⟩
  obtain ⟨j, hj, hji⟩ := Multiset.mem_map.mp hi
  have hji' : j + 1 = i := hji
  have := hmax j hj
  omega

theorem shift_inj (ha : a ≠ 0) (hb : b ≠ 0) (h : shift a = shift b) : a = b := by
  have h' := congrArg rows h
  rw [rows_shift, rows_shift] at h'
  have h'' : rows a = rows b := Multiset.map_injective (add_left_injective 1) h'
  calc a = ofRows (rows a) := (ofRows_rows ha).symm
    _ = ofRows (rows b) := by rw [h'']
    _ = b := ofRows_rows hb

/-- A shifted number is odd. -/
theorem odd_shift (n : ℕ) : Odd (shift n) := by
  rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
  intro h2
  have h1 : 1 ∈ rows (shift n) := mem_rows.mpr ⟨le_rfl, by
    rw [rowPrime_one]
    exact (Nat.mem_primeFactorsList (shift_pos n).ne').mpr ⟨Nat.prime_two, h2⟩⟩
  rw [rows_shift] at h1
  obtain ⟨j, hj, hj1⟩ := Multiset.mem_map.mp h1
  have hj1' : j + 1 = 1 := hj1
  have := one_le_of_mem_rows hj
  omega

/-- The odd numbers of a cell are the numbers of the cell in the row before it, with
each prime factor replaced by the next prime. -/
theorem odd_eq_image_shift (r k : ℕ) :
    (cell (r + 1) k).filter Odd = (cell r k).image shift := by
  ext x
  simp only [Finset.mem_filter, mem_cell, Finset.mem_image]
  constructor
  · rintro ⟨hx, hodd⟩
    obtain ⟨hk, hr, hmax⟩ := inCell_iff_rows.mp hx
    have h2 : ∀ i ∈ rows x, 2 ≤ i := by
      intro i hi
      obtain ⟨h1, hq⟩ := mem_rows.mp hi
      by_contra hlt
      have hi1 : i = 1 := by omega
      subst hi1
      rw [rowPrime_one] at hq
      exact Nat.not_even_iff_odd.mpr hodd
        (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactorsList hq))
    have h1 : ∀ i ∈ (rows x).map (· - 1), 1 ≤ i := by
      intro i hi
      obtain ⟨j, hj, hji⟩ := Multiset.mem_map.mp hi
      have hji' : j - 1 = i := hji
      have := h2 j hj
      omega
    have hback : ((rows x).map (· - 1)).map (· + 1) = rows x := by
      rw [Multiset.map_map]
      conv_rhs => rw [← Multiset.map_id (rows x)]
      refine Multiset.map_congr rfl (fun i hi => ?_)
      have := h2 i hi
      show i - 1 + 1 = i
      omega
    refine ⟨ofRows ((rows x).map (· - 1)), ?_, ?_⟩
    · refine inCell_iff_ofRows.mpr ⟨_, ?_, ?_, ?_, rfl⟩
      · rw [Multiset.card_map]
        exact hk
      · exact Multiset.mem_map.mpr ⟨r + 1, hr, Nat.add_sub_cancel r 1⟩
      · intro i hi
        obtain ⟨j, hj, hji⟩ := Multiset.mem_map.mp hi
        have hji' : j - 1 = i := hji
        have := h2 j hj
        have := hmax j hj
        omega
    · show ofRows ((rows (ofRows ((rows x).map (· - 1)))).map (· + 1)) = x
      rw [rows_ofRows h1, hback, ofRows_rows hx.pos.ne']
  · rintro ⟨y, hy, rfl⟩
    exact ⟨hy.shift, odd_shift y⟩

end Multisets
