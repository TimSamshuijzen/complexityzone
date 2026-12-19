import ChenPairs.Progressions

/-! # Sieve the prime quotient in a covering progression -/

open Chen Chen.LinearSieve Finset
open scoped Classical

namespace ChenPairs.Sieve

noncomputable section

variable {x q p : ℕ}

/-- The original sieve, absence of marks and the row truncation force
the cofactor to be a larger prime. -/
theorem progression_cofactor (hq : q ∈ moduli x) (hp : p ∈ progression 2 x q) :
    ∃ r : ℕ, r.Prime ∧ q < r ∧ p + 2 = q * r ∧ r ≤ x / q := by
  obtain ⟨hu, ht, hd⟩ := mem_filter.mp hp
  obtain ⟨hr, hz⟩ := mem_filter.mp hu
  obtain ⟨hqp, hc, _⟩ := (mem_filter.mp hq).2
  have hb : p ∈ balanced 2 x :=
    mem_filter.mpr ⟨hr, card_eq_zero.mpr hz, q, hqp, hc, ht, hd⟩
  obtain ⟨a, b, ha, hb', hab, he, _⟩ := (balanced_iff (by decide) even_two hr).mp hb
  have hqa : q = a := by
    rw [he] at hd ht
    rcases hqp.dvd_mul.mp hd with h | h
    · exact (Nat.dvd_prime ha).mp h |>.resolve_left hqp.ne_one
    · have hqb := (Nat.dvd_prime hb').mp h |>.resolve_left hqp.ne_one
      rw [hqb, sq] at ht
      exact ((Nat.mul_lt_mul_of_pos_right hab hb'.pos).not_ge ht).elim
  subst a
  refine ⟨b, hb', hab, he, (Nat.le_div_iff_mul_le hqp.pos).mpr ?_⟩
  rw [mul_comm, ← he]
  exact (regular_data hr).2.2.2.1

def rowCutoff (y : ℕ) := powerSieveCutoff (1 / 5) y
def rowPrimes (y : ℕ) := oddPrimesLE (rowCutoff y)

theorem rowPrime_data {y s : ℕ} (hs : s ∈ rowPrimes y) :
    s.Prime ∧ 2 < s ∧ s ≤ rowCutoff y :=
  ⟨oddPrimesLE_prime hs, (mem_filter.mp hs).2, (Nat.mem_primesLE.mp (mem_filter.mp hs).1).1⟩

theorem rowPrime_lt (hq : q ∈ moduli x) {s : ℕ} (hs : s ∈ rowPrimes (x / q)) : s < q := by
  obtain ⟨hqp, hc, hsq⟩ := (mem_filter.mp hq).2
  have hx : (1 : ℝ) ≤ x := by exact_mod_cast (one_le_pow₀ hqp.one_lt.le).trans hsq
  have hsz := (rowPrime_data hs).2.2
  apply Nat.cast_lt (α := ℝ) |>.mp
  calc
    _ ≤ (rowCutoff (x / q) : ℝ) := by exact_mod_cast hsz
    _ ≤ ((x / q : ℕ) : ℝ) ^ ((1 : ℝ) / 5) := Nat.floor_le (by positivity)
    _ ≤ (x : ℝ) ^ ((1 : ℝ) / 5) :=
      Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr (Nat.div_le_self x q)) (by norm_num)
    _ ≤ (x : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
    _ < q := hc

/-- All reduced residues 2/q are represented by a single negative shift.
No upper bound on this representative is needed in the logarithmic sieve. -/
theorem row_shift (hq : q ∈ moduli x) :
    ∃ H : ℕ, H.Coprime (∏ s ∈ rowPrimes (x / q), s) ∧
      (∏ s ∈ rowPrimes (x / q), s) ∣ q * H + 2 := by
  have hqp := (mem_filter.mp hq).2.1
  let M := ∏ s ∈ rowPrimes (x / q), s
  have hm : 0 < M := prod_pos (fun s hs => (rowPrime_data hs).1.pos)
  haveI : NeZero M := ⟨hm.ne'⟩
  have hqm : q.Coprime M := by
    refine Nat.coprime_prod_right_iff.mpr fun s hs => ?_
    exact (Nat.coprime_primes hqp (rowPrime_data hs).1).mpr (ne_of_gt (rowPrime_lt hq hs))
  let H := ((q : ZMod M)⁻¹ * (-2)).val
  have hd : M ∣ q * H + 2 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      ZMod.natCast_zmod_val, ← mul_assoc, ZMod.coe_mul_inv_eq_one q hqm]
    simp
  refine ⟨H, Nat.coprime_prod_right_iff.mpr fun s hs => ?_, hd⟩
  obtain ⟨hsp, hs2, _⟩ := rowPrime_data hs
  apply Nat.Coprime.symm
  refine hsp.coprime_iff_not_dvd.mpr fun h => ?_
  have hsum : s ∣ q * H + 2 := dvd_trans (dvd_prod_of_mem _ hs) hd
  exact hs2.not_ge (Nat.le_of_dvd (by decide : 0 < 2)
    ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_right h q)).mpr hsum))

/-- The arithmetic transfer keeps both primalities until the final
relaxation to primes avoiding the shifted sieve primes. -/
theorem progression_le_shift (hq : q ∈ moduli x) :
    ∃ H : ℕ, H.Coprime (∏ s ∈ rowPrimes (x / q), s) ∧
      (progression 2 x q).card ≤
        (primeShiftSiftedPrimes H (x / q) (rowPrimes (x / q))).card := by
  obtain ⟨H, hcop, hd⟩ := row_shift hq
  refine ⟨H, hcop, card_le_card_of_injOn (fun p => (p + 2) / q) ?_ ?_⟩
  · intro p hp
    obtain ⟨r, hr, hqr, he, hy⟩ := progression_cofactor hq hp
    have hreg := (mem_filter.mp (mem_filter.mp hp).1).1
    have hpp := (regular_data hreg).1
    have hqp := (mem_filter.mp hq).2.1
    change (p + 2) / q ∈ primeShiftSiftedPrimes H (x / q) (rowPrimes (x / q))
    rw [he, Nat.mul_div_cancel_left _ hqp.pos]
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hr.pos, hy⟩, hr,
      Nat.coprime_prod_left_iff.mpr fun s hs => ?_⟩
    have hsp := (rowPrime_data hs).1
    refine hsp.coprime_iff_not_dvd.mpr fun h => ?_
    have hsum : s ∣ q * H + 2 := dvd_trans (dvd_prod_of_mem _ hs) hd
    have hm : s ∣ p + (q * H + 2) := by
      rw [show p + (q * H + 2) = q * (r + H) by rw [mul_add, ← he]; omega]
      exact dvd_mul_of_dvd_right h q
    have hsp' : s ∣ p := (Nat.dvd_add_iff_left hsum).mpr hm
    have hlt := rowPrime_lt hq hs
    have hpr : q * 2 ≤ q * r := Nat.mul_le_mul_left q hr.two_le
    have hsq := ((Nat.dvd_prime hpp).mp hsp').resolve_left hsp.ne_one
    have := hqp.two_le
    omega
  · intro a ha b hb he
    have ha' := Nat.div_mul_cancel (mem_filter.mp ha).2.2
    have hb' := Nat.div_mul_cancel (mem_filter.mp hb).2.2
    change (a + 2) / q = (b + 2) / q at he
    rw [he, hb'] at ha'
    omega

end
end ChenPairs.Sieve
