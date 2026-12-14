import Multisets.TwinPrimes

/-!
# Twin primes and the largest entry of a cell

The same rows have representable maxima in every column from column two on.
The proof uses the second largest entry and the largest even entry.
-/

namespace Multisets

variable {r k n a b : ℕ}

private theorem upper_bound (h : InCell r k n) : n ≤ rowPrime r ^ k := by
  have he := List.prod_le_pow_card n.primeFactorsList (rowPrime r) h.2.2
  rwa [Nat.prod_primeFactorsList h.pos.ne', h.1] at he

/-- All factors equal to the row prime give the maximum. -/
theorem largest_entry (hr : 1 ≤ r) (k : ℕ) :
    IsGreatest {x | InCell r (k+1) x} (rowPrime r ^ (k+1)) := by
  have hp := rowPrime_prime hr
  refine ⟨inCell_iff.mpr ⟨hp, List.replicate k (rowPrime r), by simp, ?_, ?_⟩,
    fun _ hx => upper_bound hx⟩
  · intro q hq
    rw [List.eq_of_mem_replicate hq]
    exact ⟨hp, le_rfl⟩
  · rw [List.prod_replicate, pow_succ']

/-- In an odd-prime row the largest even entry has just one factor 2. -/
theorem largest_even (hr : 2 ≤ r) (k : ℕ) :
    IsGreatest {x | InCell r (k+2) x ∧ 2 ∣ x} (2 * rowPrime r ^ (k+1)) := by
  have hp : 3 ≤ rowPrime r := rowPrime_two ▸ rowPrime_mono hr
  have hm : InCell r (k+1) (rowPrime r ^ (k+1)) :=
    (largest_entry (r := r) (by omega) k).1
  refine ⟨⟨hm.mul_prime Nat.prime_two (by omega), dvd_mul_right _ _⟩, ?_⟩
  rintro x ⟨hx, hd⟩
  obtain ⟨t, ht, rfl⟩ := hx.remove_smaller Nat.prime_two (by omega) hd
  exact Nat.mul_le_mul_left 2 (upper_bound ht)

/-- Replacing one largest prime by its predecessor gives the second largest entry. -/
theorem second_largest (hr : 2 ≤ r) (k : ℕ) :
    IsGreatest {x | InCell (r+1) (k+2) x ∧ x < rowPrime (r+1) ^ (k+2)}
      (rowPrime r * rowPrime (r+1) ^ (k+1)) := by
  have hp := rowPrime_prime (r := r+1) (by omega)
  have hprev := rowPrime_lt_succ r
  have hm : InCell (r+1) (k+1) (rowPrime (r+1) ^ (k+1)) :=
    (largest_entry (r := r+1) (by omega) k).1
  refine ⟨⟨hm.mul_prime (rowPrime_prime (by omega)) hprev.le, ?_⟩, ?_⟩
  · rw [pow_succ' (n := k+1)]
    exact Nat.mul_lt_mul_of_pos_right hprev (Nat.pow_pos hp.pos)
  · rintro x ⟨hx, hlt⟩
    have hex : ∃ q ∈ x.primeFactorsList, q < rowPrime (r+1) := by
      by_contra! h
      have he := List.eq_replicate_of_mem (l := x.primeFactorsList) (a := rowPrime (r+1))
        (fun q hq => le_antisymm (hx.2.2 q hq) (h q hq))
      have he' := congrArg List.prod he
      rw [List.prod_replicate, Nat.prod_primeFactorsList hx.pos.ne', hx.1] at he'
      exact hlt.ne he'
    obtain ⟨q, hq, hltq⟩ := hex
    have hprime := Nat.prime_of_mem_primeFactorsList hq
    obtain ⟨t, ht, rfl⟩ := hx.remove_smaller hprime hltq (Nat.dvd_of_mem_primeFactorsList hq)
    exact Nat.mul_le_mul (row_gap hprime hltq) (upper_bound ht)

/-- The maximum is a sum precisely for a gap of two. The smaller addend
must be the largest even entry, and the larger must be the runner-up. -/
theorem largest_pair_iff (hr : 2 ≤ r) (k : ℕ) :
    let p := rowPrime (r+1)
    let q := rowPrime r
    SumPair (r+1) (k+2) (p ^ (k+2)) a b ↔
      p = q + 2 ∧ a = 2 * p ^ (k+1) ∧ b = q * p ^ (k+1) := by
  let p := rowPrime (r+1)
  let q := rowPrime r
  let u := p ^ (k+1)
  have hq : 3 ≤ q := rowPrime_two ▸ rowPrime_mono hr
  have hpq : q < p := rowPrime_lt_succ r
  have hpr : p.Prime := rowPrime_prime (by omega : 1 ≤ r+1)
  have hu : 0 < u := Nat.pow_pos hpr.pos
  have hgap : q + 2 ≤ p := by
    have oq : q = 2 ∨ q % 2 = 1 := (rowPrime_prime (by omega : 1 ≤ r)).eq_two_or_odd
    have op := hpr.eq_two_or_odd
    omega
  have hmax : p ^ (k+2) = p * u := pow_succ' _ _
  have hev := largest_even (r := r+1) (by omega) k
  have hsecond := second_largest hr k
  constructor
  · rintro ⟨ha, hb, hab, hs⟩
    change a + b = p ^ (k+2) at hs
    have ha' : a ≤ 2 * u := by
      have hn : ¬2 ∣ p ^ (k+2) := by
        intro h
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hpr).mp
          (Nat.prime_two.dvd_of_dvd_pow h)
        omega
      rw [← hs] at hn
      rcases (show 2 ∣ a ∨ 2 ∣ b by omega) with h | h
      · exact hev.2 ⟨ha, h⟩
      · exact hab.le.trans (hev.2 ⟨hb, h⟩)
    have hb' : b ≤ q * u := hsecond.2 ⟨hb, by
      change b < p ^ (k+2)
      have := ha.pos
      omega⟩
    have hle := Nat.mul_le_mul_right u hgap
    rw [add_mul] at hle
    have heq : p = q + 2 := Nat.mul_right_cancel hu (by rw [add_mul]; omega)
    exact ⟨heq, (by omega : a = 2*u), (by omega : b = q*u)⟩
  · rintro ⟨he, rfl, rfl⟩
    refine ⟨hev.1.1, hsecond.1.1, Nat.mul_lt_mul_of_pos_right (by omega : 2 < q) hu, ?_⟩
    change 2 * u + q * u = p ^ (k+2)
    rw [hmax, ← add_mul, add_comm 2, ← he]

/-- The maximum of the cell is a sum of two entries from that same cell. -/
def MaxIsSum (r k : ℕ) : Prop :=
  ∃ x, IsGreatest {n | InCell r k n} x ∧ ∃ a b, SumPair r k x a b

theorem max_is_sum_iff (hr : 3 ≤ r) (k : ℕ) :
    MaxIsSum r (k+2) ↔ TwinStart (rowPrime r - 2) := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  have hs : 2 ≤ s := by omega
  have hp := rowPrime_prime (by omega : 1 ≤ s+1)
  have hq := rowPrime_prime (by omega : 1 ≤ s)
  have hm := largest_entry (by omega : 1 ≤ s+1) (k+1)
  constructor
  · rintro ⟨x, hx, a, b, hab⟩
    rw [hx.unique hm] at hab
    have he := ((largest_pair_iff hs k).mp hab).1
    rw [he, Nat.add_sub_cancel]
    exact ⟨hq, he ▸ hp⟩
  · rintro ⟨ht, _⟩
    have hq3 : 3 ≤ rowPrime s := rowPrime_two ▸ rowPrime_mono hs
    have hlt := rowPrime_lt_succ s
    have hle := row_gap (r := s) ht (by omega)
    have oq := hq.eq_two_or_odd
    have op := hp.eq_two_or_odd
    have he : rowPrime (s+1) = rowPrime s + 2 := by omega
    exact ⟨_, hm, _, _, (largest_pair_iff hs k).mpr ⟨he, rfl, rfl⟩⟩

/-- For any fixed column from column two onward, infinitely many rows
have a representable maximum iff there are infinitely many twin primes. -/
theorem infinite_twins_iff_largest (k : ℕ) :
    (setOf TwinStart).Infinite ↔ {r | 3 ≤ r ∧ MaxIsSum r (k+2)}.Infinite := by
  constructor
  · intro ht
    apply Set.infinite_of_forall_exists_gt
    intro N
    obtain ⟨q, hq, hgt⟩ := ht.exists_gt (rowPrime (N + 2))
    let r := Nat.count Nat.Prime (q+2) + 1
    have he : rowPrime r = q + 2 := Nat.nth_count hq.2
    have hlarge : N + 2 < r := by
      by_contra! h
      have := rowPrime_mono h
      omega
    have hr : 3 ≤ r := by omega
    refine ⟨r, ⟨hr, (max_is_sum_iff hr k).mpr ?_⟩, by omega⟩
    rwa [he, Nat.add_sub_cancel]
  · intro h
    apply Set.infinite_of_forall_exists_gt
    intro N
    obtain ⟨r, ⟨hr, hs⟩, hgt⟩ := h.exists_gt (N+2)
    refine ⟨rowPrime r - 2, (max_is_sum_iff hr k).mp hs, ?_⟩
    cases r with
    | zero => omega
    | succ i =>
      have hle : i + 2 ≤ rowPrime (i+1) := Nat.add_two_le_nth_prime i
      omega

end Multisets

