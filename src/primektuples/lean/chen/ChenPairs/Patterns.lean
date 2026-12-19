import BitstringSieve.Counting
import ChenTheorem.Defs

/-!
# Shifted Chen pairs as bitstring-sieve starts

The smaller offset is the prime member. Factor counts use the same list
with multiplicity as `TupleTransfer.Lower.infinitelyMany_three_factors`.
-/

open BitstringSieve Finset
open scoped Classical

namespace ChenPairs

theorem ordered_pair {H : Finset ℕ} (hk : H.card = 2) :
    ∃ a b : ℕ, a < b ∧ H = {a, b} := by
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hk
  rcases lt_or_gt_of_ne hab with h | h
  · exact ⟨a, b, h, rfl⟩
  · exact ⟨b, a, h, pair_comm a b⟩

theorem nu_pair {a b : ℕ} (hab : a < b) (p : ℕ) :
    nu {a, b} p = if p ∣ b - a then 1 else 2 := by
  simp only [← Nat.modEq_iff_dvd' hab.le, Nat.ModEq, nu, image_insert, image_singleton]
  split <;> rename_i h
  · simp [h]
  · rw [card_insert_of_notMem (by simpa using h), card_singleton]

theorem admissible_iff_even {a b : ℕ} (hab : a < b) :
    Admissible {a, b} ↔ Even (b - a) := by
  rw [even_iff_two_dvd]
  constructor
  · intro ha
    have h := ha 2 Nat.prime_two
    by_contra hn
    rw [nu_pair hab, if_neg hn] at h
    exact (lt_irrefl _ h)
  · intro hd p hp
    rw [nu_pair hab]
    split
    · exact hp.one_lt
    · have hne : p ≠ 2 := by rintro rfl; contradiction
      have := hp.two_le
      omega

/-- Zero and one have empty lists, hence the lower bound on the number itself. -/
theorem isP2_iff {m : ℕ} :
    Chen.IsP2 m ↔ 1 < m ∧ m.primeFactorsList.length ≤ 2 := by
  constructor
  · rintro (hp | ⟨p, q, hp, hq, rfl⟩)
    · exact ⟨hp.one_lt, by simp [Nat.primeFactorsList_prime hp]⟩
    · refine ⟨one_lt_mul_of_lt_of_le hp.one_lt hq.one_lt.le, ?_⟩
      rw [(Nat.perm_primeFactorsList_mul hp.ne_zero hq.ne_zero).length_eq,
        Nat.primeFactorsList_prime hp, Nat.primeFactorsList_prime hq]
      simp
  · rintro ⟨hm, hlen⟩
    have prod := Nat.prod_primeFactorsList (n := m) (by omega)
    have primes : ∀ p ∈ m.primeFactorsList, Nat.Prime p :=
      fun _ hp => Nat.prime_of_mem_primeFactorsList hp
    generalize m.primeFactorsList = l at prod primes hlen
    match l with
    | [] => simp at prod; omega
    | [p] => exact Or.inl (by simpa [← prod] using primes p (by simp))
    | [p, q] => exact Or.inr ⟨p, q, primes p (by simp), primes q (by simp),
        by simpa using prod.symm⟩
    | _ :: _ :: _ :: _ => simp at hlen

/-- The only nonsquarefree P₂ values are prime squares. -/
theorem prime_square_of_not_squarefree {m : ℕ} (h : Chen.IsP2 m) (hs : ¬Squarefree m) :
    ∃ q : ℕ, q.Prime ∧ m = q * q := by
  rcases h with hp | ⟨p, q, hp, hq, rfl⟩
  · exact (hs hp.prime.squarefree).elim
  · by_cases he : p = q
    · exact ⟨q, hq, by rw [he]⟩
    · exact (hs (Nat.squarefree_mul_iff.mpr
        ⟨(Nat.coprime_primes hp hq).mpr he, hp.prime.squarefree, hq.prime.squarefree⟩)).elim

/-- Starts in [0,x]. The lower member is prime and the upper is prime or
a product of two distinct primes. -/
noncomputable def starts (a b x : ℕ) : Finset ℕ :=
  (range (x + 1)).filter fun n =>
    (n + a).Prime ∧ 1 < n + b ∧ Squarefree (n + b) ∧ (n + b).primeFactorsList.length ≤ 2

/-- The shift count uses the prime as its coordinate. At most `a` primes
precede the first start. A prime square in the upper position determines
the lower prime uniquely. -/
theorem compare_counts {a b : ℕ} (hab : a < b) (x : ℕ) :
    Chen.chenCountShift (b - a) x ≤ (starts a b x).card + a + (x + b).sqrt + 1 := by
  let small := range a
  let roots := range ((x + b).sqrt + 1)
  let good := (starts a b x).image (fun n => n + a)
  let squares := roots.image (fun q => q * q - (b - a))
  unfold Chen.chenCountShift
  refine le_trans (card_le_card (t := (good ∪ small) ∪ squares) ?_) ?_
  · intro p hp
    obtain ⟨hpx, hprime, h2⟩ := mem_filter.mp hp
    have := mem_range.mp hpx
    by_cases hpa : p < a
    · exact mem_union.mpr (.inl (mem_union.mpr (.inr (mem_range.mpr hpa))))
    by_cases hs : Squarefree (p + (b - a))
    · refine mem_union.mpr (.inl (mem_union.mpr (.inl (mem_image.mpr
        ⟨p - a, mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩, by omega⟩))))
      rw [show p - a + a = p by omega, show p - a + b = p + (b - a) by omega]
      exact ⟨hprime, (isP2_iff.mp h2).1, hs, (isP2_iff.mp h2).2⟩
    · obtain ⟨q, _, hq⟩ := prime_square_of_not_squarefree h2 hs
      refine mem_union.mpr (.inr (mem_image.mpr ⟨q, mem_range.mpr ?_, by omega⟩))
      exact Nat.lt_succ_iff.mpr (Nat.le_sqrt.mpr (by omega))
  · have hg : good.card ≤ (starts a b x).card := card_image_le
    have hs : squares.card ≤ roots.card := card_image_le
    have hsmall : small.card = a := card_range _
    have hr : roots.card = (x + b).sqrt + 1 := card_range _
    have h₁ := card_union_le good small
    have h₂ := card_union_le (good ∪ small) squares
    omega

end ChenPairs
