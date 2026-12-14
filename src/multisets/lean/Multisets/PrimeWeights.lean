import Multisets.Residues
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# From a weighted prime number theorem to the ordinary counting function

First remove the higher prime powers by dominated convergence. Then split
the prime count at x^a for fixed 0 < a < 1 and let a approach 1.
-/

open Filter Topology Finset
open ArithmeticFunction ArithmeticFunction.vonMangoldt

namespace Multisets

/-- All primes in a fixed residue class, up to a real cutoff. -/
noncomputable def classPrimes {q : ℕ} (a : ZMod q) (x : ℝ) :=
  (primesTo x).filter (fun p : ℕ => (p : ZMod q) = a)

variable {q : ℕ} (a : ZMod q)

/-- The higher prime powers have summable weights after division by n.
In the average up to N, each fixed n contributes a vanishing amount. -/
private theorem nonprime_average :
    Tendsto (fun N : ℕ => (∑ n ∈ range N, if n.Prime then (0:ℝ) else residueClass a n) / N)
      atTop (𝓝 0) := by
  let e (n : ℕ) := if n.Prime then (0:ℝ) else residueClass a n
  let f (N n : ℕ) := if n < N then e n / N else (0:ℝ)
  have he (n) : 0 ≤ e n := by
    unfold e
    split <;> simp [residueClass_nonneg]
  have h : Tendsto (fun N => ∑' n, f N n) atTop (𝓝 (∑' _n : ℕ, (0:ℝ))) := by
    apply tendsto_tsum_of_dominated_convergence (summable_residueClass_non_primes_div a)
    · intro n
      refine (tendsto_natCast_atTop_atTop.const_div_atTop (e n)).congr' ?_
      filter_upwards [eventually_gt_atTop n] with N hN
      simp only [f, if_pos hN]
    filter_upwards with N
    intro n
    change ‖f N n‖ ≤ e n / n
    by_cases hn : n < N
    · by_cases hn0 : n = 0
      · subst n
        simp [f,e]
      unfold f
      rw [if_pos hn, Real.norm_of_nonneg (div_nonneg (he n) (by positivity))]
      exact div_le_div_of_nonneg_left (he n) (by positivity) (by exact_mod_cast hn.le)
    unfold f
    rw [if_neg hn, norm_zero]
    exact div_nonneg (he n) (by positivity)
  rw [tsum_zero] at h
  refine h.congr fun N => ?_
  rw [tsum_eq_sum (s := range N) (fun n hn => if_neg (mt mem_range.mpr hn)), sum_div]
  exact sum_congr rfl fun n hn => if_pos (mem_range.mp hn)

/-- Replacing the sum of von Mangoldt weights by log weights on primes. -/
theorem class_log_limit {c : ℝ}
    (h : Tendsto (fun N : ℕ => (∑ n ∈ range N, residueClass a n) / N) atTop (𝓝 c)) :
    Tendsto (fun x : ℝ => (∑ p ∈ classPrimes a x, Real.log p) / x) atTop (𝓝 c) := by
  have ht := h.sub (nonprime_average a)
  rw [sub_zero] at ht
  have hn : Tendsto (fun x : ℝ => ⌊x⌋₊+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_succ _) tendsto_nat_floor_atTop
  have hd : Tendsto (fun x : ℝ => ((⌊x⌋₊+1:ℕ) : ℝ)/x) atTop (𝓝 1) := by
    simpa only [Nat.cast_add, Nat.cast_one, add_div, add_zero] using
      (tendsto_nat_floor_div_atTop (R := ℝ)).add ((tendsto_id (α := ℝ) (x := atTop)).const_div_atTop 1)
  have hl := (ht.comp hn).mul hd
  rw [mul_one] at hl
  refine hl.congr fun x => ?_
  simp only [Function.comp_apply, ← sub_div, ← sum_sub_distrib,
    div_mul_div_cancel₀ (by positivity : ((⌊x⌋₊+1:ℕ):ℝ) ≠ 0)]
  rw [classPrimes, primesTo, filter_filter, sum_filter]
  congr 1
  apply sum_congr rfl
  intro n _
  by_cases hp : n.Prime
  · simp [hp,residueClass,Set.indicator,vonMangoldt_apply_prime hp]
  · simp [hp]

private theorem split_log_bound {x α : ℝ} (hx : 1 < x) (hα : 0 < α) (hα' : α < 1) :
    α * (((classPrimes a x).card:ℝ) * Real.log x / x) ≤
      (∑ p ∈ classPrimes a x, Real.log p) / x + 2 * (Real.log x / x^(1-α)) := by
  let S := classPrimes a x
  let T := S.filter fun p : ℕ => (p:ℝ) < x^α
  have hx0 : 0 < x := by linarith
  have hl := Real.log_pos hx
  have ht : (T.card:ℝ) ≤ 2*x^α := by
    have hs : T ⊆ range (⌊x^α⌋₊+1) := by
      intro p hp
      exact mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_floor_iff (by positivity)).mpr
        (mem_filter.mp hp).2.le))
    have hc := Nat.cast_le (α := ℝ) |>.mpr ((card_le_card hs).trans (card_range _).le)
    rw [Nat.cast_add,Nat.cast_one] at hc
    linarith [Nat.floor_le (by positivity : 0 ≤ x^α), Real.one_le_rpow hx.le hα.le]
  have hsum : (S.card:ℝ) * (α * Real.log x) ≤
      (∑ p ∈ S, Real.log p) + (T.card:ℝ) * Real.log x := by
    rw [← nsmul_eq_mul, ← sum_const, ← nsmul_eq_mul, ← sum_const]
    unfold T
    rw [sum_filter, ← sum_add_distrib]
    apply sum_le_sum
    intro p hp
    have pp := ((mem_primesTo hx0.le).mp (mem_filter.mp hp).1).1
    split
    · linarith [Real.log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast pp.one_lt.le),
        mul_le_of_le_one_left hl.le hα'.le]
    · rename_i hn
      rw [add_zero, ← Real.log_rpow hx0]
      exact Real.log_le_log (by positivity) (le_of_not_gt hn)
  have he : x^(1-α) * x^α = x := by rw [← Real.rpow_add hx0, sub_add_cancel, Real.rpow_one]
  have herr : 2 * (Real.log x / x^(1-α)) = 2*x^α*Real.log x / x := by
    field_simp
    linear_combination 2 * Real.log x * he.symm
  rw [herr, ← add_div, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hx0.le
  change α * (↑S.card * _) ≤ _
  rw [mul_left_comm]
  exact hsum.trans (add_le_add_left (mul_le_mul_of_nonneg_right ht hl.le) _)

/-- The log weight can be removed uniformly for each fixed class. -/
theorem class_count_limit {c : ℝ} (hc : 0 < c)
    (h : Tendsto (fun N : ℕ => (∑ n ∈ range N, residueClass a n) / N) atTop (𝓝 c)) :
    Tendsto (fun x : ℝ => ((classPrimes a x).card : ℝ) * Real.log x / x) atTop (𝓝 c) := by
  have hw := class_log_limit a h
  rw [tendsto_order]
  constructor
  · intro b hb
    filter_upwards [hw.eventually_const_lt hb, eventually_gt_atTop 1] with x hx hx'
    apply hx.trans_le
    apply div_le_div_of_nonneg_right _ (by linarith)
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro p hp
    obtain ⟨pp,hle⟩ := (mem_primesTo (by linarith : 0 ≤ x)).mp (mem_filter.mp hp).1
    exact Real.log_le_log (Nat.cast_pos.mpr pp.pos) hle
  intro b hb
  have hb0 := hc.trans hb
  obtain ⟨α,hα,hα'⟩ := exists_between (show c/b < 1 by rwa [div_lt_one hb0])
  have ha := (div_pos hc hb0).trans hα
  have hl := hw.add ((logPower_limit 1 (sub_pos.mpr hα')).const_mul 2)
  simp only [pow_one,mul_zero,add_zero] at hl
  filter_upwards [hl.eventually_lt_const ((div_lt_iff₀ hb0).mp hα),
    eventually_gt_atTop 1] with x he hx
  exact (mul_lt_mul_iff_of_pos_left ha).mp ((split_log_bound a hx ha hα').trans_lt he)

end Multisets
