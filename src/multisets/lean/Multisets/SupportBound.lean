import Multisets.TwoColumns
import Multisets.Diagonal
import Multisets.Main

/-!
# A finite bound for the exceptional diagonal entries

We exclude 2 from the marked primes. This leaves exactly r-1 possible marks,
so the diagonal frequency of j marks is a square. Every ordered pair of
distinct marks of a failing entry has to be missing from the prime graph.
-/

open Finset
open scoped Classical

namespace Multisets

variable {r n : ℕ}

theorem card_rowPrimes (hr : 1 ≤ r) : (rowPrimes r).card = r := by
  rw [rowPrimes, ← Nat.count_eq_card_filter_range,
    Nat.count_succ_eq_succ_count (rowPrime_prime hr)]
  cases r with
  | zero => omega
  | succ i => exact congrArg Nat.succ (Nat.primeCounting'_nth_eq i)

noncomputable def oddPrimes (r : ℕ) := (rowPrimes r).erase 2

theorem card_oddPrimes (hr : 1 ≤ r) : (oddPrimes r).card = r-1 := by
  rw [oddPrimes, card_erase_of_mem, card_rowPrimes hr]
  exact mem_rowPrimes.mpr ⟨Nat.prime_two, (rowPrime_prime hr).two_le⟩

/-- Count ordered pairs. Including the diagonal also covers entries with
only one copy of a marked prime in the free factors. -/
noncomputable def missingPairs (r : ℕ) :=
  (rowPrimes r ×ˢ rowPrimes r).filter (fun st => st.1 = st.2 ∨ ¬ OffCenter r st.1 st.2)

noncomputable def missTwo (r : ℕ) :=
  (cell r r).filter (fun n => ¬ TwoColumns r r n)

noncomputable def missOne (r : ℕ) :=
  (cell r r).filter (fun n => gcdCount r r n = 0)

noncomputable def missBoth (r : ℕ) := missOne r ∩ missTwo r

theorem missBoth_subset (r : ℕ) : missBoth r ⊆ missTwo r := inter_subset_right

/-- The least entry cannot be the sum of two entries in the same cell. -/
theorem missBoth_pos (hr : 2 ≤ r) : 0 < (missBoth r).card := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m+2 := ⟨r-2, by omega⟩
  let r := m+2
  let w := 2 * (rowPrime r * 2^m)
  have hw : AtRank r r 1 w := (first_two hr m).1
  have noPair (x y : ℕ) (h : SumPair r r w x y) : False := by
    have hlt : x < w := by have := h.2.1.pos; have := h.2.2.2; omega
    have hempty := card_eq_zero.mp (show (before r r w).card = 0 from
      Nat.add_right_cancel (show (before r r w).card + 1 = 0+1 from hw.2))
    have hx : x ∈ before r r w := mem_before.mpr ⟨hlt,h.1⟩
    simp [hempty] at hx
  refine card_pos.mpr ⟨w, mem_inter.mpr ⟨mem_filter.mpr ⟨mem_cell.mpr hw.1, ?_⟩,
    mem_filter.mpr ⟨mem_cell.mpr hw.1, ?_⟩⟩⟩
  · apply card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_not_mem.mpr
    rintro ⟨x,y⟩ h
    exact noPair x y (mem_gcdPairs.mp h).2.1
  · rintro ⟨_,x,y,h,_⟩
    exact noPair x y h

/-- The square of the number of distinct odd free factors is bounded
by the number of missing ordered pairs. -/
theorem support_sq_le (hr : 3 ≤ r) (hn : n ∈ missTwo r) :
    hits r (oddPrimes r) n * hits r (oddPrimes r) n ≤ (missingPairs r).card := by
  obtain ⟨hc,hn⟩ := mem_filter.mp hn
  unfold hits
  rw [← card_product]
  apply card_le_card
  rintro ⟨s,t⟩ hst
  obtain ⟨hs,ht⟩ := mem_product.mp hst
  obtain ⟨hs,ds⟩ := mem_filter.mp hs
  obtain ⟨ht,dt⟩ := mem_filter.mp ht
  obtain ⟨hs2,hs⟩ := mem_erase.mp hs
  obtain ⟨ht2,ht⟩ := mem_erase.mp ht
  refine mem_filter.mpr ⟨mem_product.mpr ⟨hs,ht⟩, or_iff_not_imp_left.mpr ?_⟩
  intro hne he
  have cop := (Nat.coprime_primes (mem_rowPrimes.mp hs).1 (mem_rowPrimes.mp ht).1).mpr hne
  have hd := cop.mul_dvd_of_dvd_of_dvd ds dt
  obtain ⟨m, rfl⟩ : ∃ m, r = m+3 := ⟨r-3, by omega⟩
  exact hn (offCenter_twoColumns (mem_cell.mp hc) hs ht hs2 ht2 hd he)

noncomputable def supportBound (r : ℕ) := min (r-1) (missingPairs r).card.sqrt

/-- A finite inequality for every row, with no asymptotic assumptions. -/
theorem missTwo_le_sum (hr : 3 ≤ r) :
    (missTwo r).card ≤ ∑ j ∈ range (supportBound r + 1), ((r-1).choose j)^2 := by
  let layer (j : ℕ) := (cell r r).filter (fun n => hits r (oddPrimes r) n = j)
  have h1 : 1 ≤ r := by omega
  have he (j) : (layer j).card = ((r-1).choose j)^2 :=
    diagonal_layer h1 (erase_subset _ _) (card_oddPrimes h1) j
  have hs : missTwo r ⊆ (range (supportBound r + 1)).biUnion layer := by
    intro n hn
    refine mem_biUnion.mpr ⟨hits r (oddPrimes r) n, mem_range.mpr (Nat.lt_succ_of_le ?_),
      mem_filter.mpr ⟨(mem_filter.mp hn).1,rfl⟩⟩
    refine le_min ?_ (Nat.le_sqrt.mpr (support_sq_le hr hn))
    rw [← card_oddPrimes h1]
    exact card_le_card (filter_subset _ _)
  exact (card_le_card hs).trans (card_biUnion_le.trans (le_of_eq (sum_congr rfl fun j _ => he j)))

/-- A weighted binomial expansion avoids factorial approximations. -/
theorem missTwo_weighted (hr : 3 ≤ r) {z : ℝ} (hz : 0 < z) (hz1 : z ≤ 1) :
    ((missTwo r).card : ℝ) * (z ^ supportBound r)^2 ≤ ((z+1)^(r-1))^2 := by
  let d := supportBound r
  let m := r-1
  have hd : d ≤ m := min_le_left _ _
  have hb : ((missTwo r).card : ℝ) ≤ ∑ j ∈ range (d+1), (m.choose j : ℝ)^2 := by
    exact_mod_cast missTwo_le_sum hr
  refine (mul_le_mul_of_nonneg_right hb (sq_nonneg (z^d))).trans ?_
  rw [sum_mul]
  calc
    _ ≤ ∑ j ∈ range (d+1), (z^j * (m.choose j : ℝ))^2 := by
      apply sum_le_sum
      intro j hj
      rw [mul_pow, mul_comm]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (pow_le_pow_of_le_one hz.le hz1
          (Nat.le_of_lt_succ (mem_range.mp hj))) 2) (sq_nonneg _)
    _ ≤ (∑ j ∈ range (d+1), z^j * (m.choose j : ℝ))^2 :=
      sum_sq_le_sq_sum_of_nonneg (fun _ _ => by positivity)
    _ ≤ ((z+1)^m)^2 := by
      apply pow_le_pow_left₀ (by positivity)
      rw [add_pow]
      simp only [one_pow, mul_one]
      exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ hd))
        (fun _ _ _ => by positivity)

end Multisets
