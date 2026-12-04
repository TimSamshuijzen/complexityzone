import BitstringSieve.Basic

/-!
# Sections 2 and 3: the bitstring sieve and its symmetry

The recurrence relation (1) of the paper is formalized literally, as operations on finite
lists of bits (`NEXT1`, `AND`, `CONCAT`, `NOT`, `STRETCH`).  The main theorem
`sieve_correct` proves the two claims that the paper states without proof:

* the bitstring `S_{p_n}` is the "compact" bitstring: bit `i` is `1` exactly when `i` is
  coprime with `p_n#` (`S_eq`, `bit_eq`), and it has length `p_n#` (`length_S`, equation (2));
* `NEXT1 (S_{p_n})` is the next prime `p_{n+1}` (`NEXT1_S`): the sieve generates the primes.

Section 3 (palindromic symmetry) is `bit_symm`.

Everything in this file is proved.
-/

namespace BitstringSieve

/-- A bitstring: a finite sequence of bits.  The paper's 1-based index `i` is list position
`i - 1`. -/
abbrev Bitstring := List Bool

/-- `CONCAT(s, n)`: `n` concatenated copies of `s`. -/
def CONCAT (s : Bitstring) (n : ℕ) : Bitstring := (List.replicate n s).flatten

/-- `STRETCH(s, n)`: length `|s| · n`; bit `i` (1-based) is `s[i / n]` when `n ∣ i`, else `0`. -/
def STRETCH (s : Bitstring) (n : ℕ) : Bitstring :=
  (List.range (s.length * n)).map fun j =>
    decide (n ∣ j + 1) && s.getD ((j + 1) / n - 1) false

/-- `NOT(s)`: bitwise negation. -/
def NOT (s : Bitstring) : Bitstring := s.map (!·)

/-- `AND(s, t)`: bitwise conjunction. -/
def AND (s t : Bitstring) : Bitstring := List.zipWith (· && ·) s t

/-- `NEXT1(s)`: the 1-based index of the second `1` in `s`, or `|s| + 1` if there is none. -/
def NEXT1 (s : Bitstring) : ℕ := s.tail.findIdx (· == true) + 2

/-- One iteration of the recurrence relation (1). -/
def step (s : Bitstring) : Bitstring :=
  AND (CONCAT s (NEXT1 s)) (NOT (STRETCH s (NEXT1 s)))

/-- `S n` is the paper's bitstring `S_{p_n}`; `S 0` is the initial condition `S_1 = (1)`. -/
def S : ℕ → Bitstring
  | 0 => [true]
  | n + 1 => step (S n)

/-- The paper's `S_{p_n}[i]` (1-based index `i`). -/
def bit (n i : ℕ) : Bool := (S n).getD (i - 1) false

/-! ### The first bitstrings, computed by the recurrence itself -/

example : S 1 = [true, false] := by decide

example : S 2 = [true, false, false, false, true, false] := by decide

example : S 3 = [true, false, false, false, false, false, true, false, false, false,
    true, false, true, false, false, false, true, false, true, false,
    false, false, true, false, false, false, false, false, true, false] := by decide

example : NEXT1 (S 0) = 2 ∧ NEXT1 (S 1) = 3 ∧ NEXT1 (S 2) = 5 ∧ NEXT1 (S 3) = 7 := by decide

/-! ### Index lemmas for the five operations -/

theorem CONCAT_succ (s : Bitstring) (n : ℕ) : CONCAT s (n + 1) = s ++ CONCAT s n := by
  simp [CONCAT, List.replicate_succ]

theorem length_CONCAT (s : Bitstring) (n : ℕ) : (CONCAT s n).length = s.length * n := by
  induction n with
  | zero => simp [CONCAT]
  | succ n ih => rw [CONCAT_succ, List.length_append, ih, Nat.mul_succ, Nat.add_comm]

theorem getD_CONCAT (s : Bitstring) (n j : ℕ) (hj : j < s.length * n) :
    (CONCAT s n).getD j false = s.getD (j % s.length) false := by
  induction n generalizing j with
  | zero => simp at hj
  | succ n ih =>
    rw [CONCAT_succ]
    by_cases h : j < s.length
    · rw [List.getD_append _ _ _ _ h, Nat.mod_eq_of_lt h]
    · push_neg at h
      rw [Nat.mul_succ] at hj
      rw [List.getD_append_right _ _ _ _ h, ih _ (by omega)]
      congr 1
      conv_rhs => rw [← Nat.sub_add_cancel h]
      rw [Nat.add_mod_right]

theorem length_STRETCH (s : Bitstring) (n : ℕ) : (STRETCH s n).length = s.length * n := by
  simp [STRETCH]

theorem getD_STRETCH (s : Bitstring) (n j : ℕ) (hj : j < s.length * n) :
    (STRETCH s n).getD j false =
      (decide (n ∣ j + 1) && s.getD ((j + 1) / n - 1) false) := by
  have hj' : j < (STRETCH s n).length := by rw [length_STRETCH]; exact hj
  rw [List.getD_eq_getElem _ _ hj']
  simp [STRETCH]

theorem length_NOT (s : Bitstring) : (NOT s).length = s.length := by simp [NOT]

theorem getD_NOT (s : Bitstring) (j : ℕ) (hj : j < s.length) :
    (NOT s).getD j false = !(s.getD j false) := by
  have hj' : j < (NOT s).length := by rw [length_NOT]; exact hj
  rw [List.getD_eq_getElem _ _ hj', List.getD_eq_getElem _ _ hj]
  simp [NOT]

theorem length_AND (s t : Bitstring) : (AND s t).length = min s.length t.length := by
  simp [AND]

theorem getD_AND (s t : Bitstring) (j : ℕ) :
    (AND s t).getD j false = (s.getD j false && t.getD j false) := by
  induction s generalizing t j with
  | nil => simp [AND]
  | cons a s ih =>
    cases t with
    | nil => simp [AND]
    | cons b t =>
      cases j with
      | zero => simp [AND]
      | succ j => simpa [AND] using ih t j

theorem getD_tail (s : Bitstring) (j : ℕ) : s.tail.getD j false = s.getD (j + 1) false := by
  cases s <;> simp

/-- Two bitstrings of the same length with the same bits are equal. -/
theorem ext_getD {s t : Bitstring} (hlen : s.length = t.length)
    (h : ∀ j, j < s.length → s.getD j false = t.getD j false) : s = t := by
  apply List.ext_getElem hlen
  intro j h1 h2
  have := h j h1
  rwa [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at this

/-- Characterization of the position of the first `1`. -/
theorem findIdx_eq_of (l : List Bool) (i : ℕ) (hi : i ≤ l.length)
    (hlt : ∀ j, j < i → l.getD j false = false)
    (hat : i < l.length → l.getD i false = true) : l.findIdx (· == true) = i := by
  induction l generalizing i with
  | nil =>
    have : i = 0 := by simpa using hi
    simp [this]
  | cons b l ih =>
    cases i with
    | zero =>
      have hb : b = true := by simpa using hat (by simp)
      simp [List.findIdx_cons, hb]
    | succ i =>
      have hb : b = false := by simpa using hlt 0 (Nat.succ_pos i)
      have hrec : l.findIdx (· == true) = i := by
        apply ih
        · simpa using hi
        · intro j hj
          simpa using hlt (j + 1) (by omega)
        · intro h
          simpa using hat (by simpa using h)
      rw [List.findIdx_cons, hrec, hb]
      rfl

/-! ### The compact definition of the bitstring -/

/-- The paper's compact definition: a bitstring of length `L` whose bit `i` (1-based) is `1`
exactly when `i` is coprime with `L`.  (The paper's extra clause "`1` if `i = 1`" is
redundant, because `1` is coprime with every number.) -/
def coprimeBits (L : ℕ) : Bitstring :=
  (List.range L).map fun j => decide (Nat.Coprime (j + 1) L)

@[simp] theorem length_coprimeBits (L : ℕ) : (coprimeBits L).length = L := by
  simp [coprimeBits]

theorem getD_coprimeBits (L j : ℕ) :
    (coprimeBits L).getD j false = (decide (j < L) && decide (Nat.Coprime (j + 1) L)) := by
  by_cases h : j < L
  · have h' : j < (coprimeBits L).length := by simpa using h
    rw [List.getD_eq_getElem _ _ h']
    simp [coprimeBits, h]
  · have h' : (coprimeBits L).length ≤ j := by simpa using h
    rw [List.getD_eq_default _ _ h']
    simp [h]

theorem coprime_mod_succ (L j : ℕ) : Nat.Coprime (j % L + 1) L ↔ Nat.Coprime (j + 1) L := by
  conv_rhs => rw [← Nat.mod_add_div j L]
  rw [show j % L + L * (j / L) + 1 = (j % L + 1) + L * (j / L) by ring]
  exact (Nat.coprime_add_mul_left_left _ _ _).symm

/-- The arithmetic content of one sieve step: at index `m` the new bitstring has a `1`
exactly when `m` is coprime with `L · q`. -/
theorem sieve_bit {L q m : ℕ} (hq : q.Prime) (hm : 0 < m) (hmle : m ≤ L * q) :
    (Nat.Coprime m L ∧ ¬(q ∣ m ∧ m / q - 1 < L ∧ Nat.Coprime (m / q - 1 + 1) L)) ↔
      Nat.Coprime m (L * q) := by
  rw [Nat.coprime_mul_iff_right, Nat.coprime_comm (m := q), hq.coprime_iff_not_dvd]
  constructor
  · rintro ⟨hc, hn⟩
    refine ⟨hc, fun hd => hn ⟨hd, ?_⟩⟩
    obtain ⟨t, rfl⟩ := hd
    have hqpos := hq.pos
    have ht : 0 < t := Nat.pos_of_ne_zero (by rintro rfl; simp at hm)
    have htL : t ≤ L := by
      rw [Nat.mul_comm L q] at hmle
      exact Nat.le_of_mul_le_mul_left hmle hqpos
    rw [Nat.mul_div_cancel_left _ hqpos]
    refine ⟨by omega, ?_⟩
    rw [Nat.sub_add_cancel ht]
    exact Nat.Coprime.coprime_dvd_left (Dvd.intro_left q rfl) hc
  · rintro ⟨hc, hn⟩
    exact ⟨hc, fun h => hn h.1⟩

/-- One step of the recurrence, applied to a compact bitstring, gives the next compact
bitstring. -/
theorem step_coprimeBits {L q : ℕ} (hL : 0 < L) (hq : q.Prime) :
    AND (CONCAT (coprimeBits L) q) (NOT (STRETCH (coprimeBits L) q)) = coprimeBits (L * q) := by
  apply ext_getD
  · simp [length_AND, length_CONCAT, length_NOT, length_STRETCH]
  · intro j hj
    have hj' : j < L * q := by
      simpa [length_AND, length_CONCAT, length_NOT, length_STRETCH] using hj
    rw [getD_AND, getD_CONCAT _ _ _ (by simpa using hj'),
      getD_NOT _ _ (by simpa [length_STRETCH] using hj'),
      getD_STRETCH _ _ _ (by simpa using hj'),
      getD_coprimeBits, getD_coprimeBits, getD_coprimeBits]
    simp only [length_coprimeBits]
    have hmod : j % L < L := Nat.mod_lt _ hL
    have h1 := coprime_mod_succ L j
    have h2 := sieve_bit (L := L) hq (Nat.succ_pos j) (by omega : j + 1 ≤ L * q)
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, hmod, hj', true_and,
      h1, ← h2]
    constructor
    · rintro ⟨hc, hn⟩
      refine ⟨hc, ?_⟩
      rintro ⟨hd, hlt, hcop⟩
      simp [hd, hlt, hcop] at hn
    · rintro ⟨hc, hn⟩
      refine ⟨hc, ?_⟩
      by_contra hcon
      apply hn
      simp only [Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at hcon
      exact hcon

/-- `NEXT1` of a compact bitstring is the least `q ≥ 2` coprime with `L`. -/
theorem NEXT1_coprimeBits {L q : ℕ} (hq2 : 2 ≤ q) (hle : q ≤ L + 1)
    (hbelow : ∀ m, 2 ≤ m → m < q → ¬Nat.Coprime m L) (hq : Nat.Coprime q L) :
    NEXT1 (coprimeBits L) = q := by
  have key : (coprimeBits L).tail.findIdx (· == true) = q - 2 := by
    apply findIdx_eq_of
    · simp only [List.length_tail, length_coprimeBits]
      omega
    · intro j hj
      rw [getD_tail, getD_coprimeBits]
      have := hbelow (j + 2) (by omega) (by omega)
      simp [this]
    · intro h
      rw [getD_tail, getD_coprimeBits]
      simp only [List.length_tail, length_coprimeBits] at h
      have h1 : q - 2 + 1 < L := by omega
      have h2 : q - 2 + 1 + 1 = q := by omega
      rw [h2]
      simpa [h1] using hq
  rw [NEXT1, key]
  omega

/-! ### Correctness of the bitstring sieve -/

/-- **The bitstring sieve is correct.**  The recurrence relation (1) produces the compact
bitstring of the primorial, and `NEXT1` finds the next prime. -/
theorem sieve_correct (n : ℕ) :
    S n = coprimeBits (primorial (prm n)) ∧ NEXT1 (S n) = prm (n + 1) := by
  have hnext : ∀ n, NEXT1 (coprimeBits (primorial (prm n))) = prm (n + 1) := fun n =>
    NEXT1_coprimeBits (prm_succ_prime n).two_le (prm_succ_le_primorial_succ n)
      (fun m h2 hm => not_coprime_primorial_of_lt h2 hm) (coprime_prm_succ_primorial n)
  induction n with
  | zero =>
    have h0 : S 0 = coprimeBits (primorial (prm 0)) := by
      rw [primorial_prm_zero]
      decide
    exact ⟨h0, h0 ▸ hnext 0⟩
  | succ n ih =>
    have h1 : S (n + 1) = coprimeBits (primorial (prm (n + 1))) := by
      show step (S n) = _
      rw [step, ih.2, ih.1, primorial_prm_succ]
      exact step_coprimeBits (primorial_pos _) (prm_succ_prime n)
    exact ⟨h1, h1 ▸ hnext (n + 1)⟩

/-- The compact definition of `S_{p_n}` (Section 2). -/
theorem S_eq (n : ℕ) : S n = coprimeBits (primorial (prm n)) := (sieve_correct n).1

/-- **The bitstring sieve generates the primes**: `NEXT1(S_{p_n}) = p_{n+1}`. -/
theorem NEXT1_S (n : ℕ) : NEXT1 (S n) = prm (n + 1) := (sieve_correct n).2

/-- The same statement with Mathlib's zero-based enumeration of the primes. -/
theorem NEXT1_S_eq_nth (n : ℕ) : NEXT1 (S n) = Nat.nth Nat.Prime n := NEXT1_S n

/-- Equation (2): `|S_{p_n}| = p_n#`. -/
theorem length_S (n : ℕ) : (S n).length = primorial (prm n) := by
  rw [S_eq, length_coprimeBits]

/-- Bit `i` of `S_{p_n}` is `1` exactly when `i` is coprime with `p_n#`. -/
theorem bit_eq (n i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ primorial (prm n)) :
    bit n i = decide (Nat.Coprime i (primorial (prm n))) := by
  rw [bit, S_eq, getD_coprimeBits]
  have h3 : i - 1 < primorial (prm n) := by omega
  have h4 : i - 1 + 1 = i := by omega
  simp [h3, h4]

/-- The candidate primes of `S_{p_n}` ("the 1s after index 1"). -/
theorem bit_eq_true_iff (n i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ primorial (prm n)) :
    bit n i = true ↔ Nat.Coprime i (primorial (prm n)) := by
  rw [bit_eq n i h1 h2, decide_eq_true_eq]

/-! ### Section 3: symmetry -/

/-- **Section 3: every bitstring is palindromic** around its index of symmetry `p_n# / 2`:
the bits at the indices `i` and `p_n# - i` are equal. -/
theorem bit_symm (n i : ℕ) (h1 : 1 ≤ i) (h2 : i < primorial (prm n)) :
    bit n (primorial (prm n) - i) = bit n i := by
  rw [bit_eq n i h1 h2.le, bit_eq n _ (by omega) (by omega)]
  congr 1
  rw [eq_iff_iff]
  exact Nat.coprime_self_sub_left h2.le

end BitstringSieve
