import BitstringSieve.SingularSeries
import ChenPairs.Patterns
import ChenTheorem.Lemma9.LinearSieve.SieveProductAsymptotics

/-! # The pair singular series in the project's normalization -/

open BitstringSieve Finset Filter

namespace ChenPairs

/-- At every cutoff covering the gap, the only changes from {0,2} are
the odd primes dividing the gap. These are precisely the collisions. -/
theorem rho_pair {a b z : ℕ} (hab : a < b) (ha : Admissible {a, b})
    (hz : b - a ≤ z) :
    rho {a, b} z = rho {0, 2} z *
      ∏ p ∈ (b - a).primeFactors.filter (2 < ·), ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
  have hd : 2 ∣ b - a := even_iff_two_dvd.mp ((admissible_iff_even hab).mp ha)
  have hd0 := Nat.sub_pos_of_lt hab
  have hz2 := (Nat.le_of_dvd hd0 hd).trans hz
  have hf : (b - a).primeFactors.filter (2 < ·) =
      (oddPrimes z).filter (fun p => p ∣ b - a) := by
    ext p
    simp only [mem_filter, Nat.mem_primeFactors_of_ne_zero hd0.ne', oddPrimes, mem_range]
    exact ⟨fun ⟨⟨hp, hpd⟩, h2⟩ =>
      ⟨⟨Nat.lt_succ_iff.mpr ((Nat.le_of_dvd hd0 hpd).trans hz), hp, h2⟩, hpd⟩,
      fun ⟨⟨_, hp, h2⟩, hpd⟩ => ⟨⟨hp, hpd⟩, h2⟩⟩
  have ht : nu {0, 2} 2 = 1 := by decide
  rw [rho_eq_prod, rho_eq_prod, prod_primes_split_two _ hz2, prod_primes_split_two _ hz2,
    nu_pair hab 2, if_pos hd, ht, hf, prod_filter, mul_assoc, ← prod_mul_distrib]
  congr 1
  apply prod_congr rfl
  intro p hp
  have h2 := (mem_filter.mp hp).2.2
  have hn : ¬ p ∣ 2 - 0 := by
    simpa using (show ¬ p ∣ 2 from fun h => (Nat.le_of_dvd (by decide : 0 < 2) h).not_gt h2)
  rw [nu_pair hab, nu_pair (by decide : 0 < 2), if_neg hn]
  by_cases h : p ∣ b - a
  · have hp2 : (2 : ℝ) < p := by exact_mod_cast h2
    have hp0 : (0 : ℝ) < p := by linarith
    have hp' : (p : ℝ) - 2 ≠ 0 := by linarith
    rw [if_pos h, if_pos h, Nat.cast_one, Nat.cast_ofNat]
    field_simp
  · rw [if_neg h, if_neg h, mul_one]

/-- Both limits use exactly the same finite products over odd primes. -/
theorem twinConstant_eq : twinConstant = Chen.twinConst := by
  apply tendsto_nhds_unique twinPartial_tendsto
  refine Chen.LinearSieve.twinPartialProduct_tendsto.congr fun z => ?_
  have h : Chen.LinearSieve.oddPrimesLE z = oddPrimes z := by
    ext p
    simp only [Chen.LinearSieve.oddPrimesLE, oddPrimes, mem_filter, Nat.mem_primesLE,
      mem_range, Nat.lt_succ_iff]
    tauto
  rw [Chen.LinearSieve.twinPartialProduct, twinPartial, h]

/-- The project uses the full pair singular series. Chen separates off
the factor at two. -/
theorem singularSeries_eq {a b : ℕ} (hab : a < b) (ha : Admissible {a, b}) :
    singularSeries {a, b} = 2 * Chen.chenConst (b - a) := by
  let D := ∏ p ∈ (b - a).primeFactors.filter (2 < ·), ((p : ℝ) - 1) / ((p : ℝ) - 2)
  have h : singularSeries {a, b} = 2 * twinConstant * D := by
    apply tendsto_nhds_unique (singularPartial_tendsto {a, b})
    refine (twin_singular_series.mul_const D).congr' ?_
    filter_upwards [eventually_ge_atTop (b - a)] with z hz
    have hc : ({a, b} : Finset ℕ).card = 2 := card_eq_two.mpr ⟨a, b, hab.ne, rfl⟩
    have ht2 : ({0, 2} : Finset ℕ).card = 2 := by decide
    simp only [singularPartial, hc, ht2, rho_pair hab ha hz, D, div_mul_eq_mul_div]
  rw [h, twinConstant_eq, Chen.chenConst]
  dsimp only [D]
  ring

end ChenPairs
