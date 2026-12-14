import Multisets.Basic
import Mathlib.Data.Nat.Choose.Basic

/-!
# Counting the entries of a cell

After removing one copy of the largest prime, we count products of a fixed
number of primes with a given upper bound. Splitting according to whether the
largest allowed prime occurs gives the recurrence for combinations with repetition.
-/

namespace Multisets

/-- A product of exactly k primes, each at most p. The empty product is 1. -/
def PrimeProduct (p k n : ℕ) : Prop :=
  ∃ l : List ℕ, l.length = k ∧ (∀ q ∈ l, q.Prime ∧ q ≤ p) ∧ n = l.prod

variable {p r k n q : ℕ}

theorem PrimeProduct.pos (h : PrimeProduct p k n) : 0 < n := by
  obtain ⟨l, _, hl, rfl⟩ := h
  apply Nat.pos_of_ne_zero
  intro he
  exact (hl 0 (List.prod_eq_zero_iff.mp he)).1.ne_zero rfl

theorem PrimeProduct.cons (h : PrimeProduct p k n) (hq : q.Prime) (hle : q ≤ p) :
    PrimeProduct p (k + 1) (q * n) := by
  obtain ⟨l, rfl, hl, rfl⟩ := h
  refine ⟨q :: l, rfl, ?_, List.prod_cons.symm⟩
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact ⟨hq, hle⟩
  · exact hl x hx

theorem PrimeProduct.factor (h : PrimeProduct p k n) (hq : q.Prime) (hd : q ∣ n) :
    q ≤ p ∧ ∃ x, PrimeProduct p (k - 1) x ∧ n = q * x := by
  have hm := (Nat.mem_primeFactorsList_iff_dvd h.pos.ne' hq).mpr hd
  obtain ⟨l, rfl, hl, rfl⟩ := h
  have hperm := Nat.primeFactorsList_unique (l := l) rfl (fun x hx => (hl x hx).1)
  have hmem := hperm.mem_iff.mpr hm
  have he := List.perm_cons_erase hmem
  refine ⟨(hl q hmem).2, (l.erase q).prod, ⟨l.erase q, ?_, ?_, rfl⟩, ?_⟩
  · have := he.length_eq
    rw [List.length_cons] at this
    omega
  · exact fun x hx => hl x (List.mem_of_mem_erase hx)
  · simpa only [List.prod_cons] using he.prod_eq

theorem cell_product {r k n : ℕ} :
    InCell r (k + 1) n ↔ (rowPrime r).Prime ∧
      ∃ x, PrimeProduct (rowPrime r) k x ∧ n = rowPrime r * x := by
  rw [inCell_iff]
  constructor
  · rintro ⟨hp, l, hlen, hl, he⟩
    exact ⟨hp, l.prod, ⟨l, by omega, hl, rfl⟩, he⟩
  · rintro ⟨hp, _, ⟨l, rfl, hl, rfl⟩, he⟩
    exact ⟨hp, l, rfl, hl, he⟩

theorem InCell.pos (hn : InCell r k n) : 0 < n := by
  apply Nat.pos_of_ne_zero
  rintro rfl
  simpa using hn.2.1

theorem InCell.mul_prime (hn : InCell r k n) (hq : q.Prime) (hle : q ≤ rowPrime r) :
    InCell r (k + 1) (q * n) := by
  obtain ⟨hp, l, rfl, hl, rfl⟩ := inCell_iff.mp hn
  exact cell_product.mpr ⟨hp, _, (show PrimeProduct (rowPrime r) l.length l.prod from
    ⟨l, rfl, hl, rfl⟩).cons hq hle, mul_left_comm _ _ _⟩

/-- Removing a factor strictly below the row prime preserves the row. -/
theorem InCell.remove_smaller (hn : InCell r k n) (hq : q.Prime)
    (hlt : q < rowPrime r) (hd : q ∣ n) :
    ∃ x, InCell r (k - 1) x ∧ n = q * x := by
  obtain ⟨hp, l, rfl, hl, rfl⟩ := inCell_iff.mp hn
  have hd' := (hq.dvd_mul.mp hd).resolve_left
    (fun h => hlt.ne ((Nat.prime_dvd_prime_iff_eq hq hp).mp h))
  have hf : PrimeProduct (rowPrime r) l.length l.prod := ⟨l, rfl, hl, rfl⟩
  obtain ⟨x, hx, he⟩ := (hf.factor hq hd').2
  have hlen : 0 < l.length := by
    have hm := (Nat.mem_primeFactorsList_iff_dvd hf.pos.ne' hq).mpr hd'
    have hperm := Nat.primeFactorsList_unique (l := l) rfl (fun t ht => (hl t ht).1)
    exact List.length_pos_of_mem (hperm.mem_iff.mpr hm)
  refine ⟨rowPrime r * x, ?_, by rw [he, mul_left_comm]⟩
  rw [show l.length + 1 - 1 = l.length - 1 + 1 by omega]
  exact cell_product.mpr ⟨hp, x, hx, rfl⟩

/-- All entries of a cell, independently of any slider cutoff. -/
noncomputable def cell (r k : ℕ) : Finset ℕ := before r k (rowPrime r ^ k + 1)

@[simp] theorem mem_cell : n ∈ cell r k ↔ InCell r k n := by
  rw [cell, mem_before]
  refine and_iff_right_of_imp ?_
  intro hn
  have h := List.prod_le_pow_card n.primeFactorsList (rowPrime r) hn.2.2
  rw [Nat.prod_primeFactorsList hn.pos.ne', hn.1] at h
  exact Nat.lt_succ_of_le h

open scoped Classical in
private noncomputable def products (r k : ℕ) : Finset ℕ :=
  (Finset.range (rowPrime r ^ k + 1)).filter (PrimeProduct (rowPrime r) k)

private theorem mem_products : n ∈ products r k ↔ PrimeProduct (rowPrime r) k n := by
  classical
  rw [products, Finset.mem_filter, Finset.mem_range]
  refine and_iff_right_of_imp ?_
  rintro ⟨l, rfl, hl, rfl⟩
  exact Nat.lt_succ_of_le (l.prod_le_pow_card _ (fun x hx => (hl x hx).2))

/-- A prime below the next row prime cannot exceed the current one. -/
theorem row_gap (hq : q.Prime) (hlt : q < rowPrime (r + 1)) :
    q ≤ rowPrime r := by
  cases r with
  | zero =>
    rw [rowPrime_one] at hlt
    exact False.elim (not_lt_of_ge hq.two_le hlt)
  | succ i => exact Nat.le_nth_of_lt_nth_succ hlt hq

private theorem product_split (r k : ℕ) :
    products (r + 1) (k + 1) = products r (k + 1) ∪ cell (r + 1) (k + 1) := by
  have hp := rowPrime_prime (r := r + 1) (by omega)
  ext x
  rw [Finset.mem_union, mem_products, mem_products, mem_cell, cell_product]
  constructor
  · intro hx
    by_cases hd : rowPrime (r + 1) ∣ x
    · right
      exact ⟨hp, (hx.factor hp hd).2⟩
    · left
      obtain ⟨l, hl, hq, rfl⟩ := hx
      refine ⟨l, hl, fun q h => ⟨(hq q h).1, row_gap (hq q h).1 ?_⟩, rfl⟩
      exact lt_of_le_of_ne (hq q h).2 (fun he => hd (he ▸ List.dvd_prod h))
  · rintro (⟨l, hl, hq, rfl⟩ | ⟨_, y, hy, rfl⟩)
    · exact ⟨l, hl, fun q h => ⟨(hq q h).1, (hq q h).2.trans
        (rowPrime_mono (Nat.le_succ r))⟩, rfl⟩
    · exact hy.cons hp le_rfl

private theorem cell_card_products (hr : 1 ≤ r) (k : ℕ) :
    (cell r (k + 1)).card = (products r k).card := by
  have hp := rowPrime_prime hr
  have he : cell r (k + 1) = (products r k).image (rowPrime r * ·) := by
    ext x
    simp only [mem_cell, cell_product, hp, true_and, Finset.mem_image, mem_products]
    simp only [eq_comm]
  rw [he, Finset.card_image_of_injective _ (fun _ _ h => Nat.mul_left_cancel hp.pos h)]

private theorem products_card (r k : ℕ) :
    (products r k).card = Nat.multichoose r k := by
  induction r generalizing k with
  | zero =>
    cases k with
    | zero =>
      have he : products 0 0 = {1} := by
        ext x
        simp [mem_products, PrimeProduct]
      simp [he, Nat.multichoose]
    | succ k =>
      have he : products 0 (k + 1) = ∅ := by
        ext x
        simp only [mem_products, PrimeProduct]
        simp
        intro l hlen hl
        cases l with
        | nil => simp at hlen
        | cons a l =>
          have ha := hl a List.mem_cons_self
          exact False.elim (not_lt_of_ge (show a ≤ 1 from ha.2) ha.1.one_lt)
      simp [he, Nat.multichoose]
  | succ r ih =>
    induction k with
    | zero =>
      have he : products (r + 1) 0 = {1} := by
        ext x
        simp [mem_products, PrimeProduct]
      simp [he, Nat.multichoose]
    | succ k hk =>
      have hd : Disjoint (products r (k + 1)) (cell (r + 1) (k + 1)) := by
        rw [Finset.disjoint_left]
        intro x hx hy
        have h := (mem_cell.mp hy).2.1
        have hl := ((mem_products.mp hx).factor (Nat.prime_of_mem_primeFactorsList h)
          (Nat.dvd_of_mem_primeFactorsList h)).1
        exact not_lt_of_ge hl (rowPrime_lt_succ r)
      rw [product_split, Finset.card_union_of_disjoint hd, cell_card_products (by omega),
        hk, ih, Nat.multichoose_succ_succ]

/-- Property 5. The cell populations form Pascal's triangle. -/
theorem cell_card (hr : 1 ≤ r) (hk : 1 ≤ k) :
    (cell r k).card = (r + k - 2).choose (k - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [cell_card_products hr, products_card, Nat.multichoose_eq]
  congr 1

theorem cell_card_symm (hr : 1 ≤ r) (hk : 1 ≤ k) :
    (cell r k).card = (cell k r).card := by
  rw [cell_card hr hk, cell_card hk hr, add_comm k r,
    ← Nat.choose_symm (show k - 1 ≤ r + k - 2 by omega),
    show r + k - 2 - (k - 1) = r - 1 by omega]

/-- Every interior population is the sum of its upper and left neighbours. -/
theorem cell_card_pascal (hr : 1 ≤ r) (hk : 1 ≤ k) :
    (cell (r + 1) (k + 1)).card = (cell r (k + 1)).card + (cell (r + 1) k).card := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hr' : 1 ≤ r + 1 := by omega
  rw [cell_card_products hr', cell_card_products hr, cell_card_products hr',
    products_card, products_card, products_card, Nat.multichoose_succ_succ]

end Multisets
