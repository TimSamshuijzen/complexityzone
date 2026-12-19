import ChenPairs.Uniform

/-! # How many unmarked primes can the largest covering moduli account for? -/

open Chen Chen.LinearSieve Finset Filter
open scoped Classical Topology

namespace ChenPairs.Sieve

noncomputable section

/-- Count only the covering progressions indexed by the chosen moduli. -/
def covered (x : ℕ) (Q : Finset ℕ) := ∑ q ∈ Q, (progression 2 x q).card

def outer (x : ℕ) (a : ℝ) := (moduli x).filter fun q : ℕ => (x : ℝ) ^ a < q
def inner (x : ℕ) (a : ℝ) := (moduli x).filter fun q : ℕ => (q : ℝ) ≤ (x : ℝ) ^ a

private theorem le_half_power {q x : ℕ} (hq : q ∈ moduli x) :
    (q : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 2) := by
  rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by positivity) (by positivity)]
  exact_mod_cast (mem_filter.mp hq).2.2.2

private theorem lower_scale {q x : ℕ} (hq : q ∈ moduli x) :
    powerSieveCutoff (1 / 2) x ≤ x / q := by
  apply (Nat.le_div_iff_mul_le (mem_filter.mp hq).2.1.pos).mpr
  have hs : (powerSieveCutoff (1 / 2) x : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 2) :=
    Nat.floor_le (by positivity)
  have he := mul_le_mul hs (le_half_power hq) (by positivity) (by positivity)
  rw [← sq, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)] at he
  exact_mod_cast he

private theorem main_nonneg (x : ℕ) : 0 ≤ mainTerm 2 x := by
  have := gap_constant_pos
  unfold mainTerm
  positivity

private theorem scale_bound {x q y : ℕ} (hq : 0 < q) (hx : (1 : ℝ) < x)
    (hy : q * y ≤ x) (hl : 0.499 * Real.log x ≤ Real.log y) :
    8.05 * mainTerm 2 y ≤ 32.5 * mainTerm 2 x * (q : ℝ)⁻¹ := by
  have ht := gap_constant_pos
  have hg := Real.log_pos hx
  have hqp : (0 : ℝ) < q := by exact_mod_cast hq
  have hy' : (y : ℝ) ≤ x / (q : ℝ) :=
    (le_div_iff₀ hqp).mpr (by rw [mul_comm]; exact_mod_cast hy)
  unfold mainTerm
  calc
    _ ≤ 8.05 * (((x : ℝ) / q) * chenConst 2 / (0.499 * Real.log x) ^ 2) := by
      gcongr
    _ = (8.05 / 0.499 ^ 2) * ((x : ℝ) * chenConst 2 / Real.log x ^ 2) * (q : ℝ)⁻¹ := by
      ring
    _ ≤ _ := by gcongr; norm_num

/-- All large covering moduli at once. The threshold on x is independent of q. -/
theorem progression_upper :
    ∀ᶠ x : ℕ in atTop, ∀ q ∈ moduli x,
      ((progression 2 x q).card : ℝ) ≤ 32.5 * mainTerm 2 x * (q : ℝ)⁻¹ := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 sifted_upper
  have hs := powerSieveCutoff_tendsto (1 / 2) (by norm_num)
  have hl := log_powerSieveCutoff_div_log_tendsto (1 / 2) (by norm_num)
  filter_upwards [hs.eventually (eventually_ge_atTop (N + 1)), eventually_ge_atTop (2 : ℕ),
    hl.eventually (lt_mem_nhds (by norm_num : (0.499 : ℝ) < 1 / 2))] with x hn hx hlog
  intro q hq
  obtain ⟨H, hcop, hcard⟩ := progression_le_shift hq
  have hy := lower_scale hq
  have hx' : (1 : ℝ) < x := by exact_mod_cast (show 1 < x by omega)
  have hu := hN (x / q) (by omega) H hcop
  refine (Nat.cast_le.mpr hcard).trans (hu.trans (scale_bound (mem_filter.mp hq).2.1.pos hx'
    (Nat.mul_div_le x q) ?_))
  refine ((lt_div_iff₀ (Real.log_pos hx')).mp hlog).le.trans (Real.log_le_log ?_
    (Nat.cast_le.mpr hy))
  exact_mod_cast (show 0 < powerSieveCutoff (1 / 2) x by omega)

/-- Applies even to a subset selected after seeing the progression counts. -/
theorem covered_upper :
    ∀ᶠ x : ℕ in atTop, ∀ Q ⊆ moduli x,
      (covered x Q : ℝ) ≤ 32.5 * mainTerm 2 x * ∑ q ∈ Q, (q : ℝ)⁻¹ := by
  filter_upwards [progression_upper] with x hu
  intro Q hQ
  rw [covered, Nat.cast_sum, mul_sum]
  exact sum_le_sum fun q hq => hu q (hQ hq)

/-- Mertens' theorem at the two power endpoints. The range is strict at
the lower end and includes the square root if it is prime. -/
theorem outer_upper {a k : ℝ} (ha : 0 < a) (hb : a ≤ 1 / 2)
    (hk : 32.5 * (Real.log (1 / 2) - Real.log a) < k) :
    ∀ᶠ x : ℕ in atTop, (covered x (outer x a) : ℝ) ≤ k * mainTerm 2 x := by
  have ht := ((primeReciprocal_mertens_power_interval ha
    (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop).const_mul 32.5
  filter_upwards [ht.eventually (gt_mem_nhds hk), covered_upper, eventually_ge_atTop (2 : ℕ)]
    with x h hu hx
  have hx' : (1 : ℝ) < x := by exact_mod_cast (show 1 < x by omega)
  let A := (x : ℝ) ^ a
  let B := (x : ℝ) ^ ((1 : ℝ) / 2)
  have hlo : 1 < A := Real.one_lt_rpow hx' ha
  have hab : A ≤ B := Real.rpow_le_rpow_of_exponent_le hx'.le hb
  have hs : outer x a ⊆ (Ioc ⌊A⌋₊ ⌊B⌋₊).filter Nat.Prime := by
    intro q hq
    obtain ⟨hm, hl⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.floor_lt (by positivity : 0 ≤ A) |>.mpr hl,
      Nat.le_floor (le_half_power hm)⟩, (mem_filter.mp hm).2.1⟩
  have he := sum_le_sum_of_subset_of_nonneg (f := fun q : ℕ => (q : ℝ)⁻¹) hs
    (fun q _ _ => by positivity)
  rw [primeReciprocal_interval_sum_eq hlo hab] at he
  change 32.5 * (primeReciprocalSum B - primeReciprocalSum A) < k at h
  refine (hu _ (filter_subset _ _)).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left he (by norm_num :
    (0 : ℝ) ≤ 32.5)).trans h.le) (main_nonneg x)

theorem covered_split (x : ℕ) (a : ℝ) :
    (balanced 2 x).card = covered x (inner x a) + covered x (outer x a) := by
  rw [balanced_eq_sum (by decide) even_two, covered, covered, inner, outer]
  simpa only [not_le] using (sum_filter_add_sum_filter_not (moduli x)
    (fun q : ℕ => (q : ℝ) ≤ (x : ℝ) ^ a) (fun q => (progression 2 x q).card)).symm

/-- The same weighted lower bound after removing the outer band, with
a loss controlled by its reciprocal-prime mass. -/
theorem inner_lower {a k : ℝ} (ha : 0 < a) (hb : a ≤ 1 / 2)
    (hk : 32.5 * (Real.log (1 / 2) - Real.log a) < k) :
    ∀ᶠ x : ℕ in atTop,
      (0.6706 - k) * mainTerm 2 x + (surplus 2 x : ℝ) / 2 ≤
        ((pairs 2 x).card : ℝ) + covered x (inner x a) + ((light 2 x).card : ℝ) / 2 := by
  filter_upwards [weighted_lower (by decide : 0 < 2) even_two, outer_upper ha hb hk]
    with x hw he
  rw [covered_split x a, Nat.cast_add] at hw
  linarith only [hw, he]

theorem separated_lower :
    ∀ᶠ x : ℕ in atTop,
      0.0036 * mainTerm 2 x + (surplus 2 x : ℝ) / 2 ≤
        ((pairs 2 x).card : ℝ) + covered x (inner x 0.48995) + ((light 2 x).card : ℝ) / 2 := by
  rw [show (0.0036 : ℝ) = 0.6706 - 0.667 by norm_num]
  apply inner_lower (by norm_num) (by norm_num)
  rw [← Real.log_div (by norm_num) (by norm_num)]
  have he := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2 / 0.48995)
  linarith only [he]

end
end ChenPairs.Sieve
