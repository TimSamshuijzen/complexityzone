import Multisets.TwinPrimes

/-!
# Sums with gcd in the preceding column

The count is defined on actual pairs of addends. Removing their gcd
leaves two primes adding to a third prime. For a fixed sum n this
identifies the pairs with distinct twin endpoints dividing n / p.
-/

namespace Multisets

/-- Larger members of twin pairs up to and including the row prime. -/
noncomputable def twinEnds (r : ℕ) : Finset ℕ :=
  ((Finset.range (rowPrime r - 1)).filter TwinStart).image (· + 2)

variable {r k n g t a b : ℕ}

theorem mem_twinEnds : t ∈ twinEnds r ↔
    t.Prime ∧ (t - 2).Prime ∧ t ≤ rowPrime r := by
  simp only [twinEnds, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨q, ⟨hle, hq, hp⟩, rfl⟩
    exact ⟨hp, hq, by omega⟩
  · rintro ⟨ht, hq, hle⟩
    have := ht.two_le
    exact ⟨t - 2, ⟨by omega, hq, by rwa [Nat.sub_add_cancel ht.two_le]⟩, by omega⟩

@[simp] theorem card_twinEnds (r : ℕ) : (twinEnds r).card = twinCount (rowPrime r) := by
  rw [twinEnds, twinCount, Nat.count_eq_card_filter_range]
  exact Finset.card_image_of_injective _ (fun _ _ h => Nat.add_right_cancel h)

theorem twinCount_le (hr : 1 ≤ r) : twinCount (rowPrime r) ≤ r - 1 := by
  cases r with
  | zero => omega
  | succ i =>
    calc
      _ ≤ Nat.count Nat.Prime (rowPrime (i+1) - 1) :=
        Nat.count_mono_left (fun _ h => h.1)
      _ ≤ Nat.count Nat.Prime (rowPrime (i+1)) :=
        Nat.count_monotone _ (Nat.sub_le _ _)
      _ = i := Nat.primeCounting'_nth_eq i

/-- X(n) counts ordered-by-size pairs, never both orders of one pair. -/
noncomputable def gcdPairs (r k n : ℕ) : Finset (ℕ × ℕ) :=
  (relations r k).filter fun ab =>
    ab.1 + ab.2 = n ∧ Nat.gcd ab.1 ab.2 ∈ cell r (k-1)

noncomputable def gcdCount (r k n : ℕ) : ℕ := (gcdPairs r k n).card

theorem mem_gcdPairs : (a,b) ∈ gcdPairs r k n ↔
    InCell r k n ∧ SumPair r k n a b ∧ InCell r (k-1) (Nat.gcd a b) := by
  rw [gcdPairs, Finset.mem_filter, mem_relations]
  constructor
  · rintro ⟨⟨hs, hp⟩, he, hg⟩
    exact ⟨he ▸ hs, he ▸ hp, mem_cell.mp hg⟩
  · rintro ⟨hs, hp, hg⟩
    have he := hp.2.2.2
    exact ⟨⟨he.symm ▸ hs, he.symm ▸ hp⟩, he, mem_cell.mpr hg⟩

/-- A divisor in the preceding column leaves precisely one prime. -/
private theorem quotient_prime (hg : InCell r k g) (ht : InCell r (k+1) (t*g)) :
    t.Prime ∧ t ≤ rowPrime r := by
  have ht0 : t ≠ 0 := left_ne_zero_of_mul ht.pos.ne'
  have h := Nat.perm_primeFactorsList_mul ht0 hg.pos.ne'
  have he := h.length_eq
  rw [ht.1, List.length_append, hg.1] at he
  obtain ⟨q, hq⟩ := List.length_eq_one_iff.mp
    (show t.primeFactorsList.length = 1 by omega)
  have heq : t = q := by
    have := Nat.prod_primeFactorsList ht0
    rw [hq, List.prod_singleton] at this
    exact this.symm
  have hm : t ∈ t.primeFactorsList := by rw [hq]; exact List.mem_singleton.mpr heq
  exact ⟨Nat.prime_of_mem_primeFactorsList hm,
    ht.2.2 t (h.mem_iff.mpr (List.mem_append_left _ hm))⟩

/-- Multiplication by any allowed prime parametrizes precisely the entries
where that prime still divides the product after one row prime is removed. -/
theorem cell_factor_iff (ht : t.Prime) (hle : t ≤ rowPrime r) :
    (InCell r (k+2) n ∧ t ∣ n / rowPrime r) ↔
      ∃ g, InCell r (k+1) g ∧ n = t*g := by
  constructor
  · rintro ⟨hn, hd⟩
    obtain ⟨hp, x, hx, rfl⟩ := cell_product.mp hn
    rw [Nat.mul_div_cancel_left _ hp.pos] at hd
    obtain ⟨y, hy, he⟩ := (hx.factor ht hd).2
    exact ⟨rowPrime r * y, cell_product.mpr ⟨hp, y, hy, rfl⟩, by rw [he, mul_left_comm]⟩
  · rintro ⟨g, hg, rfl⟩
    refine ⟨hg.mul_prime ht hle, ?_⟩
    obtain ⟨hp, x, _, rfl⟩ := cell_product.mp hg
    rw [mul_left_comm, Nat.mul_div_cancel_left _ hp.pos]
    exact dvd_mul_right _ _

private theorem pair_endpoint (h : (a,b) ∈ gcdPairs r (k+2) n) :
    ∃ t ∈ twinEnds r, ∃ g, InCell r (k+1) g ∧ n = t*g ∧
      a = 2*g ∧ b = (t-2)*g := by
  obtain ⟨hn, ⟨ha, hb, hab, hs⟩, hg⟩ := mem_gcdPairs.mp h
  let g := Nat.gcd a b
  change InCell r (k+1) g at hg
  obtain ⟨x, hx⟩ := Nat.gcd_dvd_left a b
  obtain ⟨y, hy⟩ := Nat.gcd_dvd_right a b
  have ex : a = x*g := hx.trans (mul_comm _ _)
  have ey : b = y*g := hy.trans (mul_comm _ _)
  have ez : n = (x+y)*g := by rw [add_mul, ← ex, ← ey, hs]
  have hxy := Nat.lt_of_mul_lt_mul_right (show x*g < y*g by rwa [← ex, ← ey])
  have px := (quotient_prime hg (t := x) (ex ▸ ha)).1
  have py := (quotient_prime hg (t := y) (ey ▸ hb)).1
  obtain ⟨pz, hle⟩ := quotient_prime hg (t := x+y) (ez ▸ hn)
  have x2 : x = 2 := by
    have := px.two_le
    have := px.eq_two_or_odd
    have := py.eq_two_or_odd
    have := pz.eq_two_or_odd
    omega
  subst x
  exact ⟨2+y, mem_twinEnds.mpr ⟨pz, by simpa using py, hle⟩, g, hg, ez, ex, by simpa using ey⟩

private theorem endpoint_pair (ht : t ∈ twinEnds r) (hg : InCell r (k+1) g) :
    (2*g,(t-2)*g) ∈ gcdPairs r (k+2) (t*g) := by
  obtain ⟨hp, hq, hle⟩ := mem_twinEnds.mp ht
  have hgt : 2 < t-2 := by
    have := hq.two_le
    have hne : t ≠ 4 := by
      rintro rfl
      exact (by decide : ¬ Nat.Prime 4) hp
    omega
  have hcop := Nat.coprime_two_left.mpr (hq.odd_of_ne_two hgt.ne')
  refine mem_gcdPairs.mpr ⟨hg.mul_prime hp hle,
    ⟨hg.mul_prime Nat.prime_two (by omega), hg.mul_prime hq (by omega),
      Nat.mul_lt_mul_of_pos_right hgt hg.pos, ?_⟩, ?_⟩
  · rw [← add_mul, Nat.add_sub_of_le hp.two_le]
  · rwa [Nat.gcd_mul_right, hcop.gcd_eq_one, one_mul]

/-- Number of distinct marked primes in the free factors of an entry. -/
noncomputable def hits (r : ℕ) (s : Finset ℕ) (n : ℕ) : ℕ :=
  (s.filter fun t => t ∣ n / rowPrime r).card

/-- Each qualifying representation corresponds to one distinct upper twin
prime dividing n/p, even if that prime occurs several times. -/
theorem gcdCount_eq_hits (hn : InCell r (k+2) n) :
    gcdCount r (k+2) n = hits r (twinEnds r) n := by
  let f (t : ℕ) := (2 * (n/t), (t-2) * (n/t))
  have factor (t) (h : t ∈ (twinEnds r).filter (fun t => t ∣ n / rowPrime r)) :
      InCell r (k+1) (n/t) ∧ n = t * (n/t) := by
    obtain ⟨ht, hd⟩ := Finset.mem_filter.mp h
    obtain ⟨hp, _, hle⟩ := mem_twinEnds.mp ht
    obtain ⟨g, hg, he⟩ := (cell_factor_iff hp hle).mp ⟨hn, hd⟩
    rw [Nat.div_eq_of_eq_mul_right hp.pos he]
    exact ⟨hg, he⟩
  symm
  refine Finset.card_bij (fun t _ => f t) ?_ ?_ ?_
  · intro t ht
    obtain ⟨hg, he⟩ := factor t ht
    have hpair := endpoint_pair (Finset.mem_filter.mp ht).1 hg
    rw [← he] at hpair
    exact hpair
  · intro i hi j hj he
    have ed : n/i = n/j := Nat.mul_left_cancel (by decide : 0 < 2) (congrArg Prod.fst he)
    have h := (factor i hi).2.symm.trans (factor j hj).2
    rw [ed] at h
    exact Nat.mul_right_cancel (factor j hj).1.pos h
  · rintro ⟨a,b⟩ hp
    obtain ⟨t, ht, g, hg, he, rfl, rfl⟩ := pair_endpoint hp
    obtain ⟨hprime, _, hle⟩ := mem_twinEnds.mp ht
    have hd := ((cell_factor_iff hprime hle).mpr ⟨g,hg,he⟩).2
    exact ⟨t, Finset.mem_filter.mpr ⟨ht, hd⟩, by
      simp only [f, Nat.div_eq_of_eq_mul_right hprime.pos he]⟩

end Multisets
