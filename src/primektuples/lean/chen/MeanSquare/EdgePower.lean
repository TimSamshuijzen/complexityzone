import MeanSquare.Localization

/-! Sliding bands with a separate error proportional to the lag. -/

open Finset Filter Real
noncomputable section
namespace TupleTransfer.MeanSquare

variable {M x J r : ℕ} {A : ℕ → ℂ}

private lemma each_edge (hm : 0 < M) (hA : ∀ j, A (j+M) = A j)
    (J : ℕ) {h : ℕ} (hh : h < M) (hr : 0 < r) (he : min h (M-h) = r)
    {a b : ℝ} (ht : ‖transform M A h‖ ≤ M*(x*a+r*b)) :
    ‖transform M (band J A) h‖^2 ≤
      2*(M:ℝ)^2*x^2*(envelope M J r*a^2) + 2*(M:ℝ)^4*b^2 := by
  have hi : transform M (band J A) h = response M J h * transform M A h :=
    band_invert hm hA J h
  rw [hi,norm_mul,mul_pow]
  have hs := (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans
    (show ((M:ℝ)*(x*a+r*b))^2 ≤ (M:ℝ)^2*(2*(x*a)^2+2*(r*b)^2) by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg ((x:ℝ)*a-r*b)]) (sq_nonneg _))
  refine (mul_le_mul (response_le J hh hr he) hs (sq_nonneg _) (envelope_nonneg _ _ _)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right (envelope_le M J hr)
    (show 0 ≤ 2*(M:ℝ)^2*b^2 by positivity)]

/-- The lag-independent part needs RMS control on prefixes. For the
edge term proportional to r, a single RMS bound on [1,x] suffices.
Only the prefix term pays for the band width. -/
theorem edge_power (hm : M = 2*x+1) (hx : 0 < x)
    (hA : ∀ j, A (j+M) = A j) (hz : transform M A 0 = 0)
    (J : ℕ) {a b : ℕ → ℝ} {C E : ℝ}
    (ha : ∀ t, RMS t a C) (hb : RMS x b E)
    (ht : ∀ r ∈ Icc 1 x, ‖transform M A r‖ ≤ M*(x*a r+r*b r) ∧
        ‖transform M A (M-r)‖ ≤ M*(x*a r+r*b r)) :
    power M (band J A) ≤ (M:ℝ)^2*x^2*(16*J*C^2+12*E^2) := by
  have hM : 0 < M := by omega
  have hu (r) (hr : r ∈ Icc 1 x) :
      ‖transform M (band J A) r‖^2 + ‖transform M (band J A) (M-r)‖^2 ≤
        4*(M:ℝ)^2*x^2*(envelope M J r*a r^2) + 4*(M:ℝ)^4*b r^2 := by
    obtain ⟨hl,hh⟩ := mem_Icc.mp hr
    obtain ⟨hp,hn⟩ := ht r hr
    exact (add_le_add (each_edge hM hA J (by omega) hl (by omega) hp)
      (each_edge hM hA J (by omega) hl (by omega) hn)).trans_eq (by ring)
  have he := weighted_envelope (a:=fun h => a h^2) hM J x (sq_nonneg C) (fun t => (ha t).le)
  have hs := sum_le_sum hu
  conv_rhs at hs => rw [sum_add_distrib,← mul_sum,← mul_sum]
  have hz' : transform M (band J A) 0 = 0 := by
    have hc : transform M (band J A) 0 = response M J 0 * transform M A 0 := band_invert hM hA J 0
    rw [hc,hz,mul_zero]
  apply (mul_le_mul_iff_right₀ (show (0:ℝ) < M by positivity)).mp
  rw [← grid_parseval,power,split_grid _ hm,hz',norm_zero,zero_pow (by decide : 2 ≠ 0),zero_add]
  refine hs.trans ?_
  have hmx : (M:ℝ) ≤ 3*x := by exact_mod_cast (show M ≤ 3*x by omega)
  have hv := hb.le
  unfold energy at hv
  linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ 4*(M:ℝ)^2*x^2 by positivity),
    mul_le_mul_of_nonneg_left hv (show 0 ≤ 4*(M:ℝ)^4 by positivity),
    mul_le_mul_of_nonneg_right hmx (show 0 ≤ 4*(M:ℝ)^3*x*E^2 by positivity)]

end TupleTransfer.MeanSquare
