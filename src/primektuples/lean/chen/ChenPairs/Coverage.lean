import ChenPairs.Edge

/-! # What would complete coverage require? -/

open Chen Chen.LinearSieve Finset Filter
open scoped Classical Topology

namespace ChenPairs.Sieve

/-- An exponent tending to one half from either side makes the total
contribution of these moduli negligible on Chen's scale. -/
theorem outer_negligible {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 (1 / 2))) :
    Tendsto (fun x => (covered x (outer x (a x)) : ℝ) / mainTerm 2 x) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro b hb
    exact Eventually.of_forall fun x => hb.trans_le (div_nonneg (Nat.cast_nonneg _)
      (div_nonneg (mul_nonneg (Nat.cast_nonneg _) gap_constant_pos.le) (sq_nonneg _)))
  intro b hb
  let c : ℝ := (1 / 2) / (1 + b / 130)
  have hc : 0 < c := by unfold c; positivity
  have hc' : c < 1 / 2 := by
    unfold c
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hk : 32.5 * (Real.log (1 / 2) - Real.log c) < b / 2 := by
    rw [← Real.log_div (by norm_num) hc.ne', show 1 / 2 / c = 1 + b / 130 by
      unfold c; field_simp]
    linarith only [hb, Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + b / 130)]
  filter_upwards [outer_upper hc hc'.le hk, ha.eventually (lt_mem_nhds hc'),
    eventually_ge_atTop (2 : ℕ)] with x he hl hx
  have hx' : (1 : ℝ) < x := by exact_mod_cast (show 1 < x by omega)
  have hpos : 0 < mainTerm 2 x := by
    have := gap_constant_pos
    have := Real.log_pos hx'
    unfold mainTerm
    positivity
  have hs : outer x (a x) ⊆ outer x c := by
    intro q hq
    obtain ⟨hm, hq'⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨hm, (Real.rpow_le_rpow_of_exponent_le hx'.le
      (show c < a x from hl).le).trans_lt hq'⟩
  have hu : covered x (outer x (a x)) ≤ covered x (outer x c) :=
    sum_le_sum_of_subset_of_nonneg hs (fun q _ _ => Nat.zero_le _)
  exact (div_lt_iff₀ hpos).mpr (((Nat.cast_le.mpr hu).trans he).trans_lt
    (mul_lt_mul_of_pos_right (half_lt_self hb) hpos))

/-- The window and the squarefree exclusions do not lose an infinite
family of twins. At the scale x = p+2 each sufficiently large pair is regular. -/
private theorem eventually_regular_twin :
    ∀ᶠ p : ℕ in atTop, p.Prime → (p + 2).Prime → p ∈ pairs 2 (p + 2) := by
  have ht := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.1)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually (eventually_ge_atTop (2 : ℝ)), eventually_ge_atTop (3 : ℕ)]
    with p he hp hpr hn
  let n := p + 2
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn.one_lt
  have hpos := zero_lt_one.trans hn'
  have ht' : 2 ≤ (n : ℝ) ^ (0.1 : ℝ) :=
    (show 2 ≤ (p : ℝ) ^ (0.1 : ℝ) from he).trans
      (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr (by unfold n; omega)) (by norm_num))
  have hl : (n : ℝ) ^ (0.9 : ℝ) < p := by
    have hu := mul_le_mul_of_nonneg_left ht' (Real.rpow_nonneg hpos.le (0.9 : ℝ))
    rw [← Real.rpow_add hpos, show (0.9 : ℝ) + 0.1 = 1 by norm_num, Real.rpow_one] at hu
    have hnp : (n : ℝ) < 2 * p := by exact_mod_cast (show n < 2 * p by unfold n; omega)
    linarith
  have hs : p ∈ shiftedKeySievedPrimes 2 n := by
    refine mem_filter.mpr ⟨mem_range.mpr (by unfold n; omega), hpr, ?_⟩
    intro s hsp _ hsz hsd
    have heq : s = n := ((Nat.dvd_prime hn).mp hsd).resolve_left hsp.ne_one
    rw [heq] at hsz
    have hl' := Real.rpow_lt_rpow_of_exponent_lt hn' (by norm_num : (1 : ℝ) / 10 < 1)
    rw [Real.rpow_one] at hl'
    exact hl'.not_ge hsz
  refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hs, ?_⟩, hn⟩
  intro hx
  rcases (mem_filter.mp hx).2 with h | h | h | h
  · omega
  · exact hl.not_ge h
  · exact lt_irrefl _ h
  · exact h hn.squarefree

/-- Complete coverage for every sufficiently large cutoff is equivalent
to finiteness of the set of twin primes. -/
theorem eventual_cover_iff :
    (∀ᶠ x : ℕ in atTop, (unmarked 2 x).card = covered x (moduli x)) ↔
      {p : ℕ | p.Prime ∧ (p + 2).Prime}.Finite := by
  refine ⟨?_, eventual_cover_of_finite_pairs (by decide) even_two⟩
  intro he
  obtain ⟨N, hN⟩ := eventually_atTop.1 he
  obtain ⟨M, hM⟩ := eventually_atTop.1 eventually_regular_twin
  apply (Set.finite_Iic (N + M)).subset
  intro p hp
  change p ≤ N + M
  by_contra! h
  have hh := hN (p + 2) (by omega)
  have ht := card_pos.mpr ⟨p, hM p (by omega) hp.1 hp.2⟩
  rw [unmarked_split even_two, covered, ← balanced_eq_sum (by decide) even_two] at hh
  omega

end ChenPairs.Sieve
