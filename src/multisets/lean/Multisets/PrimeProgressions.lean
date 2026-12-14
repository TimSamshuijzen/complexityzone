import Multisets.PrimeWeights
import PrimeNumberTheoremAnd.Wiener

/-!
# The prime number theorem in a fixed arithmetic progression

Use the proved Wiener–Ikehara theorem with a Chebyshev bound from PNT+.
Mathlib supplies the continuation for the von Mangoldt function restricted
to a unit class. No prime counting asymptotic is assumed here.
-/

open Filter Topology Finset
open ArithmeticFunction ArithmeticFunction.vonMangoldt

namespace Multisets

variable {q : ℕ} [NeZero q] {a : ZMod q}

/-- Wiener–Ikehara applied to a single residue class. -/
theorem progression_mangoldt (ha : IsUnit a) :
    Tendsto (fun N : ℕ => (∑ n ∈ range N, residueClass a n) / N)
      atTop (𝓝 ((q.totient : ℝ)⁻¹)) := by
  apply WienerIkeharaTheorem' (f := residueClass a) (G := LFunctionResidueClassAux a)
  · exact fun n => residueClass_nonneg a n
  · intro u hu
    have habs : LSeriesSummable (fun n => (residueClass a n : ℂ)) (u:ℂ) :=
      LSeriesSummable_of_abscissaOfAbsConv_lt_re
        ((abscissaOfAbsConv_residueClass_le_one a).trans_lt (by rw [Complex.ofReal_re]; exact_mod_cast hu))
    simpa only [← nterm_eq_norm_term] using habs.norm
  · obtain ⟨C,hC⟩ := vonMangoldt_cheby
    refine ⟨C, fun n => le_trans ?_ (hC n)⟩
    apply sum_le_sum
    intro k _
    simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (residueClass_nonneg a k),
      abs_of_nonneg vonMangoldt_nonneg]
    exact residueClass_le a k
  · exact continuousOn_LFunctionResidueClassAux a
  · simpa only [Complex.ofReal_inv,Complex.ofReal_natCast] using eqOn_LFunctionResidueClassAux ha

/-- Count actual primes in a unit class, with a real cutoff. -/
theorem progression_count (ha : IsUnit a) :
    Tendsto (fun x : ℝ => ((classPrimes a x).card:ℝ) * Real.log x / x)
      atTop (𝓝 ((q.totient : ℝ)⁻¹)) :=
  class_count_limit a (inv_pos.mpr (Nat.cast_pos.mpr
    (Nat.totient_pos.mpr (NeZero.pos q)))) (progression_mangoldt ha)

/-- Modulus one gives the ordinary prime number theorem. -/
theorem prime_count_limit :
    Tendsto (fun x : ℝ => ((primesTo x).card:ℝ) * Real.log x / x) atTop (𝓝 1) := by
  have he (x : ℝ) : classPrimes (1 : ZMod 1) x = primesTo x :=
    filter_true_of_mem (fun _ _ => Subsingleton.elim _ _)
  simpa only [he,Nat.totient_one,Nat.cast_one,inv_one] using
    (progression_count (a := (1 : ZMod 1)) isUnit_one)

/-- The prime scaling used to pass from prime intervals to the grid. -/
theorem primeScaling : PrimeScaling := by
  intro y hy
  have hm := prime_count_limit.comp (rowPrime_tendsto.const_mul_atTop hy)
  have hc := (Real.tendsto_log_atTop.comp rowPrime_tendsto).const_div_atTop (Real.log y)
  have hl := (tendsto_const_nhds (x := (1:ℝ))).add hc
  rw [add_zero] at hl
  have h := (hm.div hl one_ne_zero).mul_const y
  rw [div_one,one_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1,
    (rowPrime_tendsto.const_mul_atTop hy).eventually (eventually_gt_atTop 1)] with r hr hry
  have hp : (1:ℝ) < rowPrime r := by exact_mod_cast (rowPrime_prime hr).one_lt
  have hp0 : (0:ℝ) < rowPrime r := by linarith
  have hlog := Real.log_pos hp
  have hly := Real.log_pos hry
  rw [Real.log_mul hy.ne' hp0.ne'] at hly
  simp only [Pi.div_apply,Function.comp_apply,Real.log_mul hy.ne' hp0.ne']
  have he : 1 + Real.log y / Real.log (rowPrime r) =
      (Real.log y + Real.log (rowPrime r)) / Real.log (rowPrime r) := by
    rw [add_div,div_self hlog.ne',add_comm]
  rw [he]
  field_simp
  ring

/-- Normalizing at the row prime gives the fraction of all primes in
each fixed unit class. -/
theorem progression_fraction (ha : IsUnit a) :
    Tendsto (fun r => ((classPrimes a (rowPrime r)).card:ℝ) / r)
      atTop (𝓝 ((q.totient : ℝ)⁻¹)) := by
  have he := ((progression_count ha).comp rowPrime_tendsto).div
    (prime_count_limit.comp rowPrime_tendsto) one_ne_zero
  rw [div_one] at he
  refine he.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with r hr
  have hp : (1:ℝ) < rowPrime r := by exact_mod_cast (rowPrime_prime hr).one_lt
  rw [Pi.div_apply,Function.comp_apply,Function.comp_apply,primesTo_row,card_rowPrimes hr,
    div_div_div_cancel_right₀ (by linarith : (rowPrime r:ℝ) ≠ 0),
    mul_div_mul_right _ _ (Real.log_pos hp).ne']

end Multisets
