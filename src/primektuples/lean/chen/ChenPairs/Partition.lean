import ChenPairs.Patterns

/-! # Exact split into prime pairs and prime–semiprime pairs -/

open BitstringSieve Finset
open scoped Classical

namespace ChenPairs

/-- The composite upper members in the squarefree count. -/
noncomputable def semiprimeStarts (a b x : ℕ) : Finset ℕ :=
  (range (x + 1)).filter fun n =>
    (n + a).Prime ∧ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ n + b = q * r

/-- Only the first summand counts prime tuples. The two prime factors
of a composite upper member are witnesses, so their order contributes
no multiplicity. -/
theorem count_split (a b x : ℕ) :
    (starts a b x).card = tupleCount {a, b} x + (semiprimeStarts a b x).card := by
  have hp : (starts a b x).filter (fun n => (n + b).Prime) =
      (range (x + 1)).filter (fun n => ∀ h ∈ ({a, b} : Finset ℕ), (n + h).Prime) := by
    ext n
    simp only [starts, mem_filter, forall_mem_insert, mem_singleton, forall_eq]
    constructor
    · exact fun ⟨⟨hx, h₁, _⟩, h₂⟩ => ⟨hx, h₁, h₂⟩
    · rintro ⟨hx, h₁, h₂⟩
      exact ⟨⟨hx, h₁, h₂.one_lt, h₂.prime.squarefree,
        by simp [Nat.primeFactorsList_prime h₂]⟩, h₂⟩
  have hs : (starts a b x).filter (fun n => ¬(n + b).Prime) = semiprimeStarts a b x := by
    ext n
    simp only [starts, semiprimeStarts, mem_filter]
    constructor
    · rintro ⟨⟨hx, h₁, hm, hsq, hl⟩, hn⟩
      obtain ⟨q, r, hq, hr, he⟩ := (isP2_iff.mpr ⟨hm, hl⟩).resolve_left hn
      rw [he] at hsq
      exact ⟨hx, h₁, q, r, hq, hr, (Nat.coprime_primes hq hr).mp
        (Nat.squarefree_mul_iff.mp hsq).1, he⟩
    · rintro ⟨hx, h₁, q, r, hq, hr, hne, he⟩
      obtain ⟨hm, hl⟩ := isP2_iff.mp (Or.inr ⟨q, r, hq, hr, he⟩)
      refine ⟨⟨hx, h₁, hm, ?_, hl⟩, ?_⟩
      · rw [he, Nat.squarefree_mul_iff]
        exact ⟨(Nat.coprime_primes hq hr).mpr hne, hq.prime.squarefree, hr.prime.squarefree⟩
      · rw [he]
        exact Nat.not_prime_mul hq.ne_one hr.ne_one
  rw [← card_filter_add_card_filter_not (s := starts a b x) (fun n => (n + b).Prime),
    hp, hs, tupleCount]

end ChenPairs
