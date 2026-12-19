import BitstringSieve.Border

/-!
# Sections 7 and 8: the bitmatrix sieve and the candidate prime eliminator

The bitmatrix `M_{p_{n+1}}` is the bitstring `S_{p_{n+1}}` written as `p_{n+1}` rows of
`p_n#` columns: the entry in row `r` and column `c` (both 1-based) is the bit with index
`c + (r - 1) · p_n#`.

* `matEntry_eq_true_iff`: the compact description of the bitmatrix.
* `black_column_unique_zero`: "each black column has exactly one white square".
* `bitmatrix_centrosymmetric`: the bitmatrix is centrosymmetric.
* `J q W`: the paper's `J_{p_n}` (with `q = p_n`, `W = p_{n-1}#`); `J_spec` is
  **equation (14)**, `1 + J · p_{n-1}# ≡ 0 (mod p_n)`.
* `eliminated_row_iff`: the row index of elimination, `R(c) = 1 + ((J · c) mod p_n)`.
* `sum_rowElims`: the eliminations of all rows together are the `φ(p_{n-1}#)` black columns,
  so the *average* number of eliminations per row is exactly `φ(p_{n-1}#) / p_n`.
* `table_M11`: the number of eliminations per row of `M_11`.

Everything in this file is proved.  Equation (15) of Section 8, the balance of the rows, is
in `RowBalance.lean`.
-/

set_option maxRecDepth 100000

open scoped BigOperators

namespace BitstringSieve

/-! ### The bitmatrix -/

/-- Entry (row `r`, column `c`, both 1-based) of the bitmatrix `M_{p_{n+1}}`. -/
noncomputable def matEntry (n r c : ℕ) : Bool := bit (n + 1) (c + (r - 1) * primorial (prm n))

theorem matIndex_bounds {W q r c : ℕ} (hr1 : 1 ≤ r) (hrq : r ≤ q) (hc1 : 1 ≤ c)
    (hcW : c ≤ W) : 1 ≤ c + (r - 1) * W ∧ c + (r - 1) * W ≤ W * q := by
  refine ⟨by omega, ?_⟩
  have h : (r - 1) * W + W ≤ q * W := by
    calc (r - 1) * W + W = ((r - 1) + 1) * W := by ring
      _ ≤ q * W := Nat.mul_le_mul_right W (by omega)
  rw [Nat.mul_comm W q]
  omega

/-- The compact definition of the bitmatrix: an entry is `1` exactly when its column is a
"black column" (column index coprime with `p_n#`) and its index is not a multiple of
`p_{n+1}`. -/
theorem matEntry_eq_true_iff (n r c : ℕ) (hr1 : 1 ≤ r) (hrq : r ≤ prm (n + 1))
    (hc1 : 1 ≤ c) (hcW : c ≤ primorial (prm n)) :
    matEntry n r c = true ↔
      Nat.Coprime c (primorial (prm n)) ∧
        ¬prm (n + 1) ∣ c + (r - 1) * primorial (prm n) := by
  obtain ⟨h1, h2⟩ := matIndex_bounds hr1 hrq hc1 hcW
  unfold matEntry
  rw [bit_eq_true_iff (n + 1) _ h1 (by rw [primorial_prm_succ]; exact h2),
    primorial_prm_succ, sieve_step (prm_succ_prime n), Nat.coprime_add_mul_right_left]

/-- A column whose index is not coprime with `p_n#` is entirely white. -/
theorem white_column (n r c : ℕ) (hr1 : 1 ≤ r) (hrq : r ≤ prm (n + 1)) (hc1 : 1 ≤ c)
    (hcW : c ≤ primorial (prm n)) (hwhite : ¬Nat.Coprime c (primorial (prm n))) :
    matEntry n r c = false := by
  rw [← Bool.not_eq_true, matEntry_eq_true_iff n r c hr1 hrq hc1 hcW]
  exact fun h => hwhite h.1

/-- The bitmatrix is centrosymmetric: entries whose indices add up to `p#` are equal. -/
theorem bitmatrix_centrosymmetric (n i : ℕ) (h1 : 1 ≤ i) (h2 : i < primorial (prm (n + 1))) :
    bit (n + 1) (primorial (prm (n + 1)) - i) = bit (n + 1) i :=
  bit_symm (n + 1) i h1 h2

/-! ### The candidate prime eliminator -/

/-- The paper's `J_{p_n}`, for `q = p_n` and `W = p_{n-1}#`: the inverse of `-W` modulo `q`. -/
def J (q W : ℕ) : ℕ := (-(W : ZMod q)⁻¹).val

theorem natCast_ne_zero_of_coprime {q W : ℕ} (hq : q.Prime) (hcop : Nat.Coprime W q) :
    (W : ZMod q) ≠ 0 := by
  rw [Ne, CharP.cast_eq_zero_iff (ZMod q) q]
  intro hd
  exact hq.one_lt.ne' (Nat.Coprime.eq_one_of_dvd hcop.symm hd)

theorem J_cast {q W : ℕ} (hq : q.Prime) : (J q W : ZMod q) = -(W : ZMod q)⁻¹ := by
  haveI := Fact.mk hq
  rw [J, ZMod.natCast_zmod_val]

theorem J_lt {q W : ℕ} (hq : q.Prime) : J q W < q := by
  haveI := Fact.mk hq
  exact ZMod.val_lt _

/-- **Equation (14)**: `1 + J_{p_n} · p_{n-1}# ≡ 0 (mod p_n)`. -/
theorem J_spec {q W : ℕ} (hq : q.Prime) (hcop : Nat.Coprime W q) : q ∣ 1 + J q W * W := by
  haveI := Fact.mk hq
  have hW := natCast_ne_zero_of_coprime hq hcop
  rw [← CharP.cast_eq_zero_iff (ZMod q) q]
  push_cast
  rw [J_cast hq]
  rw [neg_mul, inv_mul_cancel₀ hW, add_neg_cancel]

/-- **The row index of elimination**: in column `c`, the index `c + r' · W` is a multiple of
`q` exactly in the row `r' = (J · c) mod q`.  With the 1-based row `r = r' + 1` this is the
paper's `R(c) = 1 + ((J · c) mod p_n)`. -/
theorem eliminated_row_iff {q W c r' : ℕ} (hq : q.Prime) (hcop : Nat.Coprime W q)
    (hr' : r' < q) : q ∣ c + r' * W ↔ r' = (J q W * c) % q := by
  haveI := Fact.mk hq
  have hW := natCast_ne_zero_of_coprime hq hcop
  have hJ := J_cast (W := W) hq
  rw [← CharP.cast_eq_zero_iff (ZMod q) q]
  push_cast
  constructor
  · intro h
    have h1 : (r' : ZMod q) = ((J q W * c : ℕ) : ZMod q) := by
      push_cast
      rw [hJ]
      have h2 : (r' : ZMod q) * W = -c := by linear_combination h
      field_simp
      linear_combination h2
    have h3 := congrArg ZMod.val h1
    rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hr'] at h3
  · intro h
    have h1 : (r' : ZMod q) = ((J q W * c : ℕ) : ZMod q) := by
      rw [h, ZMod.natCast_mod]
    push_cast at h1
    rw [h1, hJ]
    rw [mul_right_comm, neg_mul, inv_mul_cancel₀ hW, neg_one_mul, add_neg_cancel]

/-- `J` is the only number below `q` that satisfies equation (14). -/
theorem J_eq_of {q W j : ℕ} (hq : q.Prime) (hcop : Nat.Coprime W q) (hj : j < q)
    (hd : q ∣ 1 + j * W) : J q W = j := by
  have h := (eliminated_row_iff (c := 1) hq hcop hj).mp hd
  rw [Nat.mul_one, Nat.mod_eq_of_lt (J_lt hq)] at h
  exact h.symm

theorem J_pos {q W : ℕ} (hq : q.Prime) (hcop : Nat.Coprime W q) : 0 < J q W := by
  by_contra h
  have h0 : J q W = 0 := by omega
  have hd := J_spec hq hcop
  rw [h0, Nat.zero_mul, Nat.add_zero] at hd
  exact hq.one_lt.ne' (Nat.dvd_one.mp hd)

/-- The values of `J_p` for the first six primes, as listed in the paper. -/
theorem J_values :
    J 2 1 = 1 ∧ J 3 2 = 1 ∧ J 5 6 = 4 ∧ J 7 30 = 3 ∧ J 11 210 = 10 ∧ J 13 2310 = 10 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact J_eq_of (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact J_eq_of (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact J_eq_of (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact J_eq_of (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact J_eq_of (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact J_eq_of (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **"Each black column has exactly one white square."** -/
theorem black_column_unique_zero (n c : ℕ) (hc1 : 1 ≤ c) (hcW : c ≤ primorial (prm n))
    (hblack : Nat.Coprime c (primorial (prm n))) :
    ∃! r, (1 ≤ r ∧ r ≤ prm (n + 1)) ∧ matEntry n r c = false := by
  have hq := prm_succ_prime n
  have hcop := (coprime_prm_succ_primorial n).symm
  have key : ∀ r, 1 ≤ r → r ≤ prm (n + 1) →
      (matEntry n r c = false ↔
        r - 1 = (J (prm (n + 1)) (primorial (prm n)) * c) % prm (n + 1)) := by
    intro r hr1 hrq
    rw [← Bool.not_eq_true, matEntry_eq_true_iff n r c hr1 hrq hc1 hcW,
      ← eliminated_row_iff hq hcop (by omega)]
    constructor
    · intro h
      by_contra hcon
      exact h ⟨hblack, hcon⟩
    · exact fun h hcon => hcon.2 h
  have hlt : (J (prm (n + 1)) (primorial (prm n)) * c) % prm (n + 1) < prm (n + 1) :=
    Nat.mod_lt _ hq.pos
  refine ⟨(J (prm (n + 1)) (primorial (prm n)) * c) % prm (n + 1) + 1,
    ⟨⟨by omega, by omega⟩, ?_⟩, ?_⟩
  · rw [key _ (by omega) (by omega)]
    omega
  · rintro r ⟨⟨hr1, hrq⟩, hr⟩
    have := (key r hr1 hrq).mp hr
    omega

/-- Manipulating `J` does not change which columns are eliminated in the first row. -/
theorem first_row_independent_of_J {q j c : ℕ} (hq : q.Prime) (hj : 0 < j) (hjq : j < q) :
    (j * c) % q = 0 ↔ q ∣ c := by
  rw [← Nat.dvd_iff_mod_eq_zero, hq.dvd_mul]
  constructor
  · rintro (h | h)
    · exact absurd h (Nat.not_dvd_of_pos_of_lt hj hjq)
    · exact h
  · exact Or.inr

/-! ### Eliminations per row -/

/-- The number of candidate primes eliminated in row `r' + 1` of the bitmatrix with `q` rows
and `W` columns. -/
def rowElims (q W r' : ℕ) : ℕ :=
  ((Finset.Ico 1 (1 + W)).filter fun c => Nat.Coprime W c ∧ q ∣ c + r' * W).card

/-- All rows together eliminate one candidate prime per black column: `φ(W)` in total.  So
the average number of eliminations per row is exactly `φ(p_{n-1}#) / p_n`. -/
theorem sum_rowElims {q W : ℕ} (hq : q.Prime) (hcop : Nat.Coprime W q) :
    ∑ r' ∈ Finset.range q, rowElims q W r' = Nat.totient W := by
  rw [← Nat.filter_coprime_Ico_eq_totient W 1,
    Finset.card_eq_sum_card_fiberwise (f := fun c => (J q W * c) % q)
      (t := Finset.range q) (fun c _ => Finset.mem_range.mpr (Nat.mod_lt _ hq.pos))]
  apply Finset.sum_congr rfl
  intro r' hr'
  rw [rowElims, Finset.filter_filter]
  congr 1
  apply Finset.filter_congr
  intro c _
  rw [eliminated_row_iff hq hcop (Finset.mem_range.mp hr'), eq_comm]

/-- The number of eliminations in the rows `1, …, 11` of the bitmatrix `M_11` (`J_11 = 10`).
They add up to `φ(210) = 48`; the average is `4 4/11`. -/
theorem table_M11 :
    (List.range 11).map (rowElims 11 210) = [5, 4, 4, 5, 3, 6, 3, 5, 4, 4, 5] := by
  decide

end BitstringSieve
