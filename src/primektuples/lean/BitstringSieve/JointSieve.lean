import BitstringSieve.OvertoneLedger

/-!
Trial-prime intersections and unordered divisor partitions on one sample.
The local binary bound in ORDERED_TRIALS.md.
-/
open Finset BitstringSieve.OvertoneLedger
namespace BitstringSieve.JointSieve

variable {u X m n : ℕ}

def hits (X m : ℕ) := (m.primeFactors.filter (fun p => p * p ≤ X)).card

theorem hits_bounds (hm : eligible u m) (hx : m ≤ X) :
    hits X m ≤ m.primeFactors.card ∧ m.primeFactors.card ≤ hits X m + 1 := by
  let s := m.primeFactors.filter (fun p => p * p ≤ X)
  let t := m.primeFactors.filter (fun p => X < p * p)
  have ht : t.card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro p hp q hq
    obtain ⟨hp',hpX⟩ := mem_filter.mp hp
    obtain ⟨hq',hqX⟩ := mem_filter.mp hq
    by_contra he
    have hc := (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp')
      (Nat.prime_of_mem_primeFactors hq')).mpr he
    have hdiv := hc.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp')
      (Nat.dvd_of_mem_primeFactors hq')
    have hle := (Nat.le_of_dvd (lt_trans Nat.zero_lt_one hm.1) hdiv).trans hx
    rcases le_total p q with h|h
    · exact (not_le.mpr hpX) ((Nat.mul_le_mul_left p h).trans hle)
    · exact (not_le.mpr hqX) ((Nat.mul_le_mul_right q h).trans hle)
  have hu : m.primeFactors ⊆ s ∪ t := by
    intro p hp
    rcases le_or_gt (p * p) X with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨hp,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hp,h⟩)
  exact ⟨card_filter_le _ _, (card_le_card hu).trans
    ((card_union_le s t).trans (Nat.add_le_add_left ht _))⟩

structure Row where
  i : ℤ
  a : ℤ
  b : ℤ
  prime : ℤ
  deriving DecidableEq

def row (X m : ℕ) : Row :=
  ⟨hits X m, (tau m - 2) / 2, (tau3 m - 3 * tau m + 3) / 6, primeBit m⟩

/-! A per-member trial cutoff. This bound needs no ternary divisor counts. -/

theorem four_hits (hm : eligible u m) (hc : m.primeFactors.card = 4) :
    hits m m = 4 := by
  suffices hh : ∀ p ∈ m.primeFactors, p * p ≤ m by
    rw [hits, filter_eq_self.mpr hh, hc]
  intro p hp
  let s := m.primeFactors.erase p
  have hs : s.card = 3 := by
    rw [show s = m.primeFactors.erase p from rfl, card_erase_of_mem hp, hc]
  have he : p * (∏ q ∈ s, q) = m := by
    rw [show s = m.primeFactors.erase p from rfl, mul_prod_erase _ (fun q : ℕ => q) hp,
        Nat.prod_primeFactors_of_squarefree hm.2.1]
  have hl : (u+1)^3 ≤ ∏ q ∈ s, q := by
    calc
      _ = ∏ _q ∈ s, (u+1) := by rw [prod_const,hs]
      _ ≤ ∏ q ∈ s, q := prod_le_prod' fun q hq => hm.2.2.2 q (mem_of_mem_erase hq)
  apply le_of_not_gt
  intro h
  have hg : (∏ q ∈ s, q) < p := by
    apply lt_of_not_ge
    intro h'
    exact (not_le.mpr h) ((Nat.mul_le_mul_left p h').trans_eq he)
  apply (not_le.mpr hm.2.2.1)
  calc
    _ ≤ (u+1)^6 := Nat.pow_le_pow_right (by omega) (by decide)
    _ = (u+1)^3 * (u+1)^3 := pow_add (u+1) 3 3
    _ ≤ p * (∏ q ∈ s, q) := Nat.mul_le_mul (hl.trans hg.le) hl
    _ = m := he

-- Keeping the unused small-prime and two-hit semiprime rows lets the
-- same table work for a wider range of cutoffs.
def localRows : List Row :=
  [⟨0,0,0,1⟩, ⟨1,0,0,1⟩, ⟨1,1,0,0⟩, ⟨2,1,0,0⟩,
   ⟨2,3,1,0⟩, ⟨3,3,1,0⟩, ⟨4,7,6,0⟩]

theorem local_classify (hm : eligible u m) : row m m ∈ localRows := by
  have hs := hm.2.1
  obtain ⟨lo,hi⟩ := few hm
  obtain ⟨ha,hb⟩ := hits_bounds hm (le_refl m)
  have he := four_hits hm
  simp only [row, tau_eq hs, tau3_eq hs, primeBit, prime_iff_single hs]
  interval_cases m.primeFactors.card <;> interval_cases hits m m <;> first | decide | omega

def binaryWeight (x y : Row) : ℤ :=
  3 - 2 * (x.i + y.i) + x.i * (x.i - 1) + y.i * (y.i - 1)
  - x.a - y.a - x.a * y.a + 2 * (x.a * y.i + y.a * x.i)
  - x.i * y.i * (x.i + y.i - 2)

set_option maxHeartbeats 800000 in
theorem binary_table :
    ∀ x ∈ localRows, ∀ y ∈ localRows, binaryWeight x y ≤ 3 * (x.prime * y.prime) := by
  decide

theorem cancels (y : Row) :
    binaryWeight ⟨1,1,0,0⟩ y = 0 ∧ binaryWeight y ⟨1,1,0,0⟩ = 0 := by
  constructor <;> simp only [binaryWeight] <;> ring

theorem semiprime_row (hm : eligible u m) (hc : m.primeFactors.card = 2) :
    row m m = ⟨1,1,0,0⟩ := by
  obtain ⟨p,q,hne,he⟩ := card_eq_two.mp hc
  have hp := (Nat.prime_of_mem_primeFactors
    (show p ∈ m.primeFactors by simp [he])).pos
  have hq := (Nat.prime_of_mem_primeFactors
    (show q ∈ m.primeFactors by simp [he])).pos
  have hl := Nat.prod_primeFactors_of_squarefree hm.2.1
  rw [he, prod_insert (by simpa using hne), prod_singleton] at hl
  have hh : hits m m = 1 := by
    unfold hits
    rw [he, ← hl]
    rcases lt_or_gt_of_ne hne with h|h
    · have h₁ := Nat.mul_lt_mul_of_pos_left h hp
      have h₂ := Nat.mul_lt_mul_of_pos_right h hq
      rw [show ({q} : Finset ℕ) = insert q ∅ from rfl, filter_insert, filter_insert]
      simp [h₁.le, not_le.mpr h₂]
    · have h₁ := Nat.mul_lt_mul_of_pos_left h hp
      have h₂ := Nat.mul_lt_mul_of_pos_right h hq
      rw [show ({q} : Finset ℕ) = insert q ∅ from rfl, filter_insert, filter_insert]
      simp [h₂.le, not_le.mpr h₁]
  simp only [row, hh, tau_eq hm.2.1, tau3_eq hm.2.1, primeBit,
    prime_iff_single hm.2.1, hc]
  decide

theorem semiprime_zero (hm : eligible u m) (hc : m.primeFactors.card = 2) (y : Row) :
    binaryWeight (row m m) y = 0 ∧ binaryWeight y (row m m) = 0 := by
  rw [semiprime_row hm hc]
  exact cancels y

/-- Write t = f*k where k is the product of the two trials on t. -/
theorem switch_test {a f k t : ℕ} (ht : t = f*k) (hf : 0 < f) :
    X < a*k ↔ f*X < a*t := by
  rw [ht, mul_left_comm a f k]
  constructor
  · exact fun h => Nat.mul_lt_mul_of_pos_left h hf
  · intro h
    apply lt_of_not_ge
    intro he
    exact (not_le.mpr h) (Nat.mul_le_mul_left f he)

def localTotal (A : Finset ℕ) (g : ℕ) : ℤ :=
  ∑ n ∈ A, binaryWeight (row n n) (row (n+g) (n+g))

theorem local_bound {A : Finset ℕ} {g : ℕ}
    (h : ∀ n ∈ A, eligible u n ∧ eligible u (n+g)) :
    localTotal A g ≤ 3 * pairs A g := by
  rw [localTotal, pairs, mul_sum]
  refine sum_le_sum fun n hn => ?_
  exact binary_table _ (local_classify (h n hn).1) _ (local_classify (h n hn).2)

theorem local_supply {g : ℕ} (A : ℕ → Finset ℕ)
    (h : ∀ u, ∀ n ∈ A u, eligible u n ∧ eligible u (n+g))
    (hpos : ∀ b : ℕ, ∃ u ≥ b, 0 < localTotal (A u) g) :
    ∀ b : ℕ, ∃ p > b, p.Prime ∧ (p+g).Prime := by
  intro b
  obtain ⟨u,hu,ht⟩ := hpos b
  have hp : 0 < pairs (A u) g := by linarith only [ht, local_bound (h u)]
  by_contra hn
  apply hp.ne'
  unfold pairs
  apply sum_eq_zero
  intro p hmem
  by_cases h₁ : p.Prime
  · have hh : u < p := (h u p hmem).1.2.2.2 p (by simp [h₁.primeFactors])
    have h₂ : ¬ (p+g).Prime := fun he => hn ⟨p,hu.trans_lt hh,h₁,he⟩
    simp [primeBit,h₂]
  simp [primeBit,h₁]

end BitstringSieve.JointSieve
