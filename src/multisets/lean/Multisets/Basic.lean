import Mathlib.Data.Nat.Factors
import Mathlib.NumberTheory.PrimeCounting

/-!
# The prime multiset grid

Rows, columns and positions are one-based as in `../index.html`. We consider
the full grid, before the slider hides numbers above the chosen bound.
-/

namespace Multisets

/-- The prime labelling row `r`. The sentinel 1 makes row zero empty. -/
noncomputable def rowPrime : ℕ → ℕ
  | 0 => 1
  | r + 1 => Nat.nth Nat.Prime r

@[simp] theorem rowPrime_one : rowPrime 1 = 2 := Nat.nth_prime_zero_eq_two
@[simp] theorem rowPrime_two : rowPrime 2 = 3 := Nat.nth_prime_one_eq_three
@[simp] theorem rowPrime_three : rowPrime 3 = 5 := Nat.nth_prime_two_eq_five
@[simp] theorem rowPrime_four : rowPrime 4 = 7 := Nat.nth_prime_three_eq_seven
@[simp] theorem rowPrime_five : rowPrime 5 = 11 := Nat.nth_prime_four_eq_eleven

theorem rowPrime_prime {r : ℕ} (hr : 1 ≤ r) : (rowPrime r).Prime := by
  cases r with
  | zero => omega
  | succ i => exact Nat.prime_nth_prime i

theorem rowPrime_lt_succ (r : ℕ) : rowPrime r < rowPrime (r + 1) := by
  cases r with
  | zero => simp [rowPrime]
  | succ i => exact Nat.nth_strictMono Nat.infinite_setOf_prime (Nat.lt_succ_self i)

theorem rowPrime_mono : Monotone rowPrime :=
  (strictMono_nat_of_lt_succ rowPrime_lt_succ).monotone

theorem seven_le_rowPrime {r : ℕ} (hr : 4 ≤ r) : 7 ≤ rowPrime r :=
  rowPrime_four ▸ rowPrime_mono hr

/-- Column `k` counts prime factors with multiplicity. The largest factor is
the prime labelling row `r`. -/
def InCell (r k n : ℕ) : Prop :=
  n.primeFactorsList.length = k ∧ rowPrime r ∈ n.primeFactorsList ∧
    ∀ q ∈ n.primeFactorsList, q ≤ rowPrime r

/-- One copy of the largest prime can be set aside. The remaining factors
may occur in any order, and may include more copies of that prime. -/
theorem inCell_iff {r k n : ℕ} :
    InCell r k n ↔ (rowPrime r).Prime ∧ ∃ l : List ℕ,
      l.length + 1 = k ∧ (∀ q ∈ l, q.Prime ∧ q ≤ rowPrime r) ∧ n = rowPrime r * l.prod := by
  constructor
  · rintro ⟨hlen, hp, hmax⟩
    have hperm := List.perm_cons_erase hp
    have hn : n ≠ 0 := by
      rintro rfl
      simp at hp
    refine ⟨Nat.prime_of_mem_primeFactorsList hp, n.primeFactorsList.erase (rowPrime r),
      hperm.length_eq.symm.trans hlen, ?_, ?_⟩
    · intro q hq
      have h := List.mem_of_mem_erase hq
      exact ⟨Nat.prime_of_mem_primeFactorsList h, hmax q h⟩
    · simpa only [Nat.prod_primeFactorsList hn, List.prod_cons] using hperm.prod_eq
  · rintro ⟨hp, l, hlen, hq, rfl⟩
    have hperm := Nat.primeFactorsList_unique (List.prod_cons (a := rowPrime r) (l := l))
      (by
        intro q h
        rcases List.mem_cons.mp h with rfl | h
        · exact hp
        · exact (hq q h).1)
    refine ⟨hperm.length_eq.symm.trans hlen, hperm.mem_iff.mp List.mem_cons_self, ?_⟩
    intro q h
    rcases List.mem_cons.mp (hperm.mem_iff.mpr h) with rfl | h
    · exact le_rfl
    · exact (hq q h).2

/-- Three distinct numbers in increasing order, with no assumptions about
their factorization beyond membership in the cell. -/
def HasThree (r k : ℕ) : Prop :=
  ∃ a b c, InCell r k a ∧ InCell r k b ∧ InCell r k c ∧ a < b ∧ b < c

open scoped Classical in
/-- All entries appearing before the value `n` in this cell. -/
noncomputable def before (r k n : ℕ) : Finset ℕ :=
  (Finset.range n).filter (InCell r k)

theorem mem_before {r k n x : ℕ} : x ∈ before r k n ↔ x < n ∧ InCell r k x := by
  simp [before]

/-- Position `i` means that exactly `i - 1` entries are smaller. -/
def AtRank (r k i n : ℕ) : Prop :=
  InCell r k n ∧ (before r k n).card + 1 = i

variable {r k i a b : ℕ}

theorem AtRank.first (ha : InCell r k a) (hmin : ∀ x, InCell r k x → a ≤ x) :
    AtRank r k 1 a := by
  have h : before r k a = ∅ := by
    ext x
    simp [mem_before]
    intro hlt hm
    exact not_lt_of_ge (hmin x hm) hlt
  exact ⟨ha, by simp [h]⟩

/-- To advance one position it suffices to rule out every intervening entry. -/
theorem AtRank.next (ha : AtRank r k i a) (hb : InCell r k b) (hab : a < b)
    (hgap : ∀ x, InCell r k x → x < b → x ≤ a) : AtRank r k (i + 1) b := by
  have h : before r k b = insert a (before r k a) := by
    ext x
    rw [Finset.mem_insert, mem_before, mem_before]
    constructor
    · rintro ⟨hlt, hm⟩
      rcases (hgap x hm hlt).eq_or_lt with he | hlt'
      · exact Or.inl he
      · exact Or.inr ⟨hlt', hm⟩
    · rintro (rfl | ⟨hlt, hm⟩)
      · exact ⟨hab, ha.1⟩
      · exact ⟨hlt.trans hab, hm⟩
  have hnot : a ∉ before r k a := by simp [mem_before]
  exact ⟨hb, by rw [h, Finset.card_insert_of_not_mem hnot, ha.2]⟩

theorem AtRank.unique (ha : AtRank r k i a) (hb : AtRank r k i b) : a = b := by
  have lt_card {x y : ℕ} (hx : InCell r k x) (hxy : x < y) :
      (before r k x).card < (before r k y).card := by
    apply Finset.card_lt_card
    refine ⟨?_, fun h => ?_⟩
    · intro z hz
      obtain ⟨hzx, hm⟩ := mem_before.mp hz
      exact mem_before.mpr ⟨hzx.trans hxy, hm⟩
    · exact (lt_irrefl x) (mem_before.mp (h (mem_before.mpr ⟨hxy, hx⟩))).1
  have ca := ha.2
  have cb := hb.2
  rcases lt_trichotomy a b with h | h | h
  · have := lt_card ha.1 h
    omega
  · exact h
  · have := lt_card hb.1 h
    omega

end Multisets
