import Multisets.Relations

/-!
# Additive relations in the first three rows

Cancel common prime factors. If no prime divides both addends, the three
products have disjoint prime supports. With just 2, 3 and 5 available, each
must be a pure power. The equal factor counts then force the exponent to be 1.
-/

namespace Multisets

variable {x y z p q k r n a b : ℕ}

private theorem small_prime (hp : p.Prime) (hle : p ≤ 5) : p = 2 ∨ p = 3 ∨ p = 5 := by
  have := hp.two_le
  have := hp.eq_two_or_odd
  omega

private theorem product_has_prime (h : PrimeProduct 5 (k + 1) x) :
    ∃ p, p.Prime ∧ p ≤ 5 ∧ p ∣ x := by
  obtain ⟨l, hl, hf, rfl⟩ := h
  cases l with
  | nil => simp at hl
  | cons p l =>
    have hp := hf p List.mem_cons_self
    exact ⟨p, hp.1, hp.2, List.dvd_prod List.mem_cons_self⟩

/-- If two different primes are unavailable, all factors must be identical. -/
private theorem pure_power (h : PrimeProduct 5 (k + 1) x)
    (hp : p.Prime) (hp5 : p ≤ 5) (hq : q.Prime) (hq5 : q ≤ 5)
    (hne : p ≠ q) (hpx : ¬p ∣ x) (hqx : ¬q ∣ x) :
    x = 2 ^ (k + 1) ∨ x = 3 ^ (k + 1) ∨ x = 5 ^ (k + 1) := by
  obtain ⟨d, hd, hd5, hdx⟩ := product_has_prime h
  have hdp : d ≠ p := fun e => hpx (e ▸ hdx)
  have hdq : d ≠ q := fun e => hqx (e ▸ hdx)
  have hp' := small_prime hp hp5
  have hq' := small_prime hq hq5
  have hd' := small_prime hd hd5
  obtain ⟨l, hl, hf, rfl⟩ := h
  have he : l = List.replicate l.length d := by
    apply List.eq_replicate_of_mem
    intro t ht
    have htp : t ≠ p := fun e => hpx (List.dvd_prod (e ▸ ht))
    have htq : t ≠ q := fun e => hqx (List.dvd_prod (e ▸ ht))
    have := small_prime (hf t ht).1 (hf t ht).2
    omega
  have he' : l.prod = d ^ (k + 1) := by rw [he, List.prod_replicate, hl]
  rcases hd' with rfl | rfl | rfl <;> omega

private theorem power_gap (k : ℕ) :
    2 ^ (k + 2) + 3 ^ (k + 2) < (5 : ℕ) ^ (k + 2) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ 2 (k + 2), pow_succ 3 (k + 2), pow_succ 5 (k + 2)]
    omega

private theorem products_sum (hx : PrimeProduct 5 k x) (hy : PrimeProduct 5 k y)
    (hz : PrimeProduct 5 k z) (hlt : x < y) (hs : x + y = z) :
    ∃ g, x = 2*g ∧ y = 3*g ∧ z = 5*g := by
  induction k generalizing x y z with
  | zero =>
    simp [PrimeProduct] at hx hy
    omega
  | succ k ih =>
    by_cases h : ∃ p, p.Prime ∧ p ∣ x ∧ p ∣ y
    · obtain ⟨p, hp, hpx, hpy⟩ := h
      obtain ⟨u, hu, rfl⟩ := (hx.factor hp hpx).2
      obtain ⟨v, hv, rfl⟩ := (hy.factor hp hpy).2
      have hpz : p ∣ z := hs ▸ dvd_add hpx hpy
      obtain ⟨w, hw, rfl⟩ := (hz.factor hp hpz).2
      rw [← mul_add] at hs
      obtain ⟨g, rfl, rfl, rfl⟩ := ih hu hv hw (Nat.lt_of_mul_lt_mul_left hlt)
        (Nat.mul_left_cancel hp.pos hs)
      exact ⟨p*g, mul_left_comm _ _ _, mul_left_comm _ _ _, mul_left_comm _ _ _⟩
    · obtain ⟨p, hp, hp5, hpx⟩ := product_has_prime hx
      obtain ⟨q, hq, hq5, hqy⟩ := product_has_prime hy
      obtain ⟨t, ht, ht5, htz⟩ := product_has_prime hz
      have hpy : ¬p ∣ y := fun hd => h ⟨p, hp, hpx, hd⟩
      have hqx : ¬q ∣ x := fun hd => h ⟨q, hq, hd, hqy⟩
      have hpz : ¬p ∣ z := by rwa [← hs, ← Nat.dvd_add_iff_right hpx]
      have hqz : ¬q ∣ z := by rwa [← hs, ← Nat.dvd_add_iff_left hqy]
      have htx : ¬t ∣ x := fun hd =>
        h ⟨t, ht, hd, (Nat.dvd_add_iff_right hd).mpr (hs.symm ▸ htz)⟩
      have hty : ¬t ∣ y := fun hd =>
        h ⟨t, ht, (Nat.dvd_add_iff_left hd).mpr (hs.symm ▸ htz), hd⟩
      have ax := pure_power hx hq hq5 ht ht5 (fun e => hqz (e.symm ▸ htz)) hqx htx
      have ay := pure_power hy hp hp5 ht ht5 (fun e => hpz (e.symm ▸ htz)) hpy hty
      have az := pure_power hz hp hp5 hq hq5 (fun e => hpy (e.symm ▸ hqy)) hpz hqz
      have h23 := Nat.pow_lt_pow_left (by decide : 2 < 3) (Nat.succ_ne_zero k)
      have h35 := Nat.pow_lt_pow_left (by decide : 3 < 5) (Nat.succ_ne_zero k)
      have hxpos := hx.pos
      have he : x = 2 ^ (k+1) ∧ y = 3 ^ (k+1) ∧ z = 5 ^ (k+1) := by omega
      cases k with
      | zero => exact ⟨1, by simpa using he⟩
      | succ k =>
        exact False.elim ((power_gap k).ne (by rw [← he.1, ← he.2.1, ← he.2.2, hs]))

private theorem small_product (hr : r ≤ 3) (hn : InCell r k n) : PrimeProduct 5 k n := by
  have hp := rowPrime_mono hr
  rw [rowPrime_three] at hp
  exact ⟨_, hn.1, fun q h => ⟨Nat.prime_of_mem_primeFactorsList h, (hn.2.2 q h).trans hp⟩,
    (Nat.prod_primeFactorsList hn.pos.ne').symm⟩

/-- Neither of the first two rows admits a sum inside one cell. -/
theorem no_sum_first_rows (hr : r ≤ 2) (hn : InCell r k n) : ¬SumPair r k n a b := by
  rintro ⟨ha, hb, hab, hs⟩
  have h3 : r ≤ 3 := by omega
  obtain ⟨g, _, _, he⟩ := products_sum (small_product h3 ha) (small_product h3 hb)
    (small_product h3 hn) hab hs
  have h := hn.2.2 5 ((Nat.mem_primeFactorsList_iff_dvd hn.pos.ne' Nat.prime_five).mpr ⟨g, he⟩)
  have := rowPrime_mono hr
  rw [rowPrime_two] at this
  omega

/-- Property 3. Every relation in row three is a multiple of 2 + 3 = 5. -/
theorem row_three_sum (hn : InCell 3 k n) (h : SumPair 3 k n a b) :
    ∃ g, a = 2*g ∧ b = 3*g ∧ n = 5*g :=
  products_sum (small_product le_rfl h.1) (small_product le_rfl h.2.1)
    (small_product le_rfl hn) h.2.2.1 h.2.2.2

theorem row_three_unique {c d : ℕ} (hn : InCell 3 k n)
    (hab : SumPair 3 k n a b) (hcd : SumPair 3 k n c d) : a = c ∧ b = d := by
  obtain ⟨g, ha, hb, hg⟩ := row_three_sum hn hab
  obtain ⟨f, hc, hd, hf⟩ := row_three_sum hn hcd
  omega

/-- A row-three entry is representable precisely when it contains two fives. -/
theorem row_three_iff (hn : InCell 3 k n) :
    (∃ a b, SumPair 3 k n a b) ↔ 25 ∣ n := by
  constructor
  · rintro ⟨a, b, hab⟩
    obtain ⟨g, ha, _, he⟩ := row_three_sum hn hab
    have hd := Nat.dvd_of_mem_primeFactorsList hab.1.2.1
    rw [rowPrime_three] at hd
    omega
  · intro hd
    obtain ⟨_, l, rfl, hl, he⟩ := inCell_iff.mp hn
    rw [rowPrime_three] at he
    have h5 : 5 ∣ l.prod := by omega
    have hmem := (Nat.mem_primeFactorsList_iff_dvd
      (show l.prod ≠ 0 by have := hn.pos; omega) Nat.prime_five).mpr h5
    have hperm := Nat.primeFactorsList_unique (l := l) rfl (fun x hx => (hl x hx).1)
    have hm : InCell 3 l.length l.prod := by
      refine ⟨hperm.length_eq.symm, by rwa [rowPrime_three], ?_⟩
      exact fun q h => (hl q (hperm.mem_iff.mpr h)).2
    have := hm.pos
    exact ⟨_, _, hm.mul_prime Nat.prime_two (by simp), hm.mul_prime Nat.prime_three (by simp),
      by omega, by omega⟩

end Multisets
