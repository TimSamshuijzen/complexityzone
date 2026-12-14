import Multisets.FirstDouble
import Multisets.Products

/-!
# Position of the first double sum

With u = p·2^m, scale each entry n to 4n/u. Eleven possible indices
are below 100. The factors 11, 3³, 3²·5 and 3⁴ account for all variation.
-/

namespace Multisets

private def indices (wide three four : Bool) : Finset ℕ :=
  smallValues.toFinset.filter fun i =>
    i < 100 ∧ (i = 88 → wide = true) ∧
    (i = 54 ∨ i = 90 → three = true) ∧ (i = 81 → four = true)

private theorem indices_card (w t f : Bool) :
    (indices w t f).card + 1 =
      8 + (if w then 1 else 0) + (if t then 2 else 0) + (if f then 1 else 0) := by
  cases w <;> cases t <;> cases f <;> decide

private def available (r m : ℕ) := indices (decide (5 ≤ r)) (decide (1 ≤ m)) (decide (2 ≤ m))

private theorem mem_available {r m i : ℕ} :
    i ∈ available r m ↔ i ∈ smallValues ∧ i < 100 ∧ (i = 88 → 5 ≤ r) ∧
      (i = 54 ∨ i = 90 → 1 ≤ m) ∧ (i = 81 → 2 ≤ m) := by
  simp [available, indices]

variable {r m i n : ℕ}

private theorem available_of_entry (hr : 4 ≤ r) (hn : InCell r (m + 3) n)
    (hlt : n < 25 * (rowPrime r * 2 ^ m)) :
    ∃ i ∈ available r m, 4 * n = i * (rowPrime r * 2 ^ m) := by
  obtain ⟨i, hi, he⟩ := scaled_entry hn hlt.le
  refine ⟨i, mem_available.mpr ⟨hi, ?_, ?_, ?_, ?_⟩, he⟩
  · exact Nat.lt_of_mul_lt_mul_right (a := rowPrime r * 2 ^ m) (by omega)
  · rintro rfl
    have hd : 11 ∣ n := ⟨2 * (rowPrime r * 2 ^ m), by omega⟩
    have h11 := hn.2.2 11 ((Nat.mem_primeFactorsList_iff_dvd hn.pos.ne' (by decide)).mpr hd)
    by_contra! h
    rw [show r = 4 by omega, rowPrime_four] at h11
    omega
  · intro h
    by_contra! hm
    have h7 := seven_le_rowPrime hr
    have := (rowPrime_prime (r := r) (by omega)).eq_two_or_odd
    rw [show m = 0 by omega, pow_zero, mul_one] at he
    rcases h with rfl | rfl <;> omega
  · rintro rfl
    have h7 := seven_le_rowPrime hr
    have := (rowPrime_prime (r := r) (by omega)).eq_two_or_odd
    by_contra! hm
    rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl <;> simp at he <;> omega

private theorem entry_of_available (hr : 4 ≤ r) (hi : i ∈ available r m) :
    ∃ n, InCell r (m + 3) n ∧ 4 * n = i * (rowPrime r * 2 ^ m) := by
  obtain ⟨h, hlt, h11, h3, h4⟩ := mem_available.mp hi
  have h7 := seven_le_rowPrime hr
  have pair {q s : ℕ} (hq : q.Prime) (hs : s.Prime) (hq7 : q ≤ 7) (hs7 : s ≤ 7) :=
    two_factors hr m hq hs hq7 hs7
  simp only [smallValues, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, pair Nat.prime_two Nat.prime_two (by decide) (by decide), by ring⟩
  · exact ⟨_, pair Nat.prime_two Nat.prime_three (by decide) (by decide), by ring⟩
  · exact ⟨_, pair Nat.prime_three Nat.prime_three (by decide) (by decide), by ring⟩
  · exact ⟨_, pair Nat.prime_two Nat.prime_five (by decide) (by decide), by ring⟩
  · obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    exact ⟨_, (two_threes (r := r) (by omega) j).mul_prime Nat.prime_three (by omega),
      by ring⟩
  · exact ⟨_, pair Nat.prime_two Nat.prime_seven (by decide) le_rfl, by ring⟩
  · exact ⟨_, pair Nat.prime_three Nat.prime_five (by decide) (by decide), by ring⟩
  · obtain ⟨j, rfl⟩ : ∃ j, m = j + 2 := ⟨m - 2, by omega⟩
    have h := (two_threes (r := r) (by omega) j).mul_prime Nat.prime_three (by omega)
    exact ⟨_, h.mul_prime Nat.prime_three (by omega), by ring⟩
  · exact ⟨_, pair Nat.prime_three Nat.prime_seven (by decide) le_rfl, by ring⟩
  · have hle : 11 ≤ rowPrime r := rowPrime_five ▸ rowPrime_mono (h11 rfl)
    exact ⟨_, single_factor (r := r) (by omega) (m + 1) (by decide : Nat.Prime 11) hle, by ring⟩
  · obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    exact ⟨_, (two_threes (r := r) (by omega) j).mul_prime Nat.prime_five (by omega),
      by ring⟩
  · omega

/-- Property 2. In column m + 3 the ranks are 8, 10, 11 in row four
and 9, 11, 12 in all later rows, for m = 0, m = 1 and m ≥ 2. -/
theorem first_double_rank (hr : 4 ≤ r) (m : ℕ) :
    AtRank r (m + 3)
      (8 + (if 5 ≤ r then 1 else 0) + (if 1 ≤ m then 2 else 0) + (if 2 ≤ m then 1 else 0))
      (25 * (rowPrime r * 2 ^ m)) := by
  let u := rowPrime r * 2 ^ m
  have hu : 0 < u := Nat.mul_pos (rowPrime_prime (by omega : 1 ≤ r)).pos (Nat.pow_pos (by decide))
  have he : (before r (m + 3) (25*u)).image (4 * ·) = (available r m).image (· * u) := by
    ext x
    simp only [Finset.mem_image, mem_before]
    constructor
    · rintro ⟨n, ⟨hlt, hn⟩, rfl⟩
      obtain ⟨i, hi, h⟩ := available_of_entry hr hn hlt
      exact ⟨i, hi, h.symm⟩
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨n, hn, h⟩ := entry_of_available hr hi
      have hlt := Nat.mul_lt_mul_of_pos_right (mem_available.mp hi).2.1 hu
      change 4 * n = i * u at h
      exact ⟨n, ⟨by omega, hn⟩, h⟩
  have hc := congrArg Finset.card he
  rw [Finset.card_image_of_injective _ (fun _ _ h => Nat.mul_left_cancel (by decide : 0 < 4) h),
      Finset.card_image_of_injective _ (fun _ _ h => Nat.mul_right_cancel hu h)] at hc
  refine ⟨(first_double_sum hr m).1.1.1, ?_⟩
  rw [hc, available, indices_card]
  simp

end Multisets
