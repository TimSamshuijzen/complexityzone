import MeanSquare.Wrap

/-! Transform estimates for the forward and wrapped lags of a band. -/

open Finset Filter Real
noncomputable section
namespace TupleTransfer.MeanSquare

variable {x M J : ℕ}

private lemma split_grid (u : ℕ → ℝ) (hm : M = 2*x+1) :
    ∑ i ∈ range M, u i = u 0 + ∑ h ∈ Icc 1 x, (u h + u (M-h)) := by
  have he : range M = insert 0 (Icc 1 x ∪ Ioc x (2*x)) := by ext; simp; omega
  have hi : ∑ h ∈ Ioc x (2*x), u h = ∑ h ∈ Icc 1 x, u (M-h) := by
    refine sum_nbij' (M-·) (M-·) ?_ ?_ ?_ ?_ ?_ <;> simp <;> intros <;> first | omega | congr 1;omega
  rw [he,sum_insert (by simp),sum_union (by rw [disjoint_left];simp;omega),hi,sum_add_distrib]

private lemma reflect_energy (a : ℕ → ℝ) (hm : M = 2*x+1) :
    ∑ h ∈ Icc 1 x, a (M-h)^2 ≤ energy M a := by
  have hs := split_grid (fun i => a i ^ 2) hm
  rw [sum_add_distrib] at hs
  have he : ∑ i ∈ range M, a i^2 ≤ a 0^2+energy M a := by
    rw [add_comm,energy,sum_one,← sum_range_succ' (fun i => a i^2)]
    exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_succ _)) fun i _ _ => sq_nonneg _
  have hn := energy_nonneg x a
  unfold energy at hn
  linarith only [hs,he,hn]

lemma centered_zero (f g : ℕ → ℝ) (hx : 2*x < M) :
    transform M (centered M x f g) 0 = 0 := by
  have hz (α : ℝ) : phase α 0 = 1 := by rw [phase,e_eq];exact ⟨0,by simp⟩
  have ht := spectrum_invert f g hx (Nat.zero_le x)
  simp only [hz,one_mul] at ht
  simp only [transform,hz,one_mul,centered,sum_sub_distrib,ht,sum_const,card_range,nsmul_eq_mul,
    sub_self]

private lemma pair_power (f g a : ℕ → ℝ) (hm : M = 2*x+1)
    (J : ℕ) {r : ℕ} (hr : r ∈ Icc 1 x) (hp : |corr x f g r| ≤ x*a r)
    (hn : |corr (r-1) f g (M-r) + reverseCorr x f g r| ≤ x*a r + r*a (M-r)) :
    let T := transform M (band J (centered M x f g))
    ‖T r‖^2 + ‖T (M-r)‖^2 ≤
      3*(M:ℝ)^2*x^2*(envelope M J r*a r^2) + 2*(M:ℝ)^4*a (M-r)^2 := by
  obtain ⟨hr0,hrx⟩ := mem_Icc.mp hr
  have hM : 0 < M := by omega
  have hx : 2*x < M := by omega
  have ht (h) : transform M (band J (centered M x f g)) h =
      response M J h * transform M (centered M x f g) h :=
    band_invert hM (centered_period hM x f g) J h
  have he : transform M (centered M x f g) r = (M:ℂ)*corr x f g r :=
    centered_invert f g hx hr0 hrx
  dsimp only
  rw [ht,ht,he,reverse_invert f g hr0 hrx hm]
  simp only [norm_mul,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,mul_pow]
  have hu : ‖response M J r‖^2 ≤ envelope M J r :=
    response_le J (by omega) hr0 (by omega)
  have hv : ‖response M J (M-r)‖^2 ≤ envelope M J r :=
    response_le J (by omega) hr0 (by omega)
  have h1 := mul_le_mul hu (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hp 2)
    (sq_nonneg (M:ℝ))) (by positivity) (envelope_nonneg _ _ _)
  have hs := (pow_le_pow_left₀ (abs_nonneg _) hn 2).trans
    (show ((x:ℝ)*a r+r*a (M-r))^2 ≤ 2*((x:ℝ)*a r)^2 + 2*((r:ℝ)*a (M-r))^2 by
      nlinarith [sq_nonneg ((x:ℝ)*a r-r*a (M-r))])
  have h2 := mul_le_mul hv (mul_le_mul_of_nonneg_left hs (sq_nonneg (M:ℝ)))
    (by positivity) (envelope_nonneg _ _ _)
  linarith only [h1,h2,mul_le_mul_of_nonneg_right (envelope_le M J hr0)
    (show 0 ≤ 2*(M:ℝ)^2*a (M-r)^2 by positivity)]

/-- Linear in the width J. Squaring a pointwise estimate for every
summand separately would cost J². -/
theorem localized_power (f g a : ℕ → ℝ) (hm : M = 2*x+1) (hx : 0 < x)
    (hj : 0 < J) {C : ℝ} (ha : ∀ t, RMS t a C)
    (hp : ∀ r ∈ Icc 1 x, |corr x f g r| ≤ x*a r)
    (hn : ∀ r ∈ Icc 1 x, |corr (r-1) f g (M-r) + reverseCorr x f g r| ≤ x*a r + r*a (M-r)) :
    power M (band J (centered M x f g)) ≤ 30*(M:ℝ)^2*J*x^2*C^2 := by
  have hM : 0 < M := by omega
  have he := weighted_envelope (a:=fun h => a h^2) hM J x (sq_nonneg C) (fun t => (ha t).le)
  have ht := (reflect_energy a hm).trans (ha M).le
  have hu := sum_le_sum (s:=Icc 1 x) (fun r hr =>
    pair_power f g a hm J hr (hp r hr) (hn r hr))
  conv_rhs at hu => rw [sum_add_distrib,← mul_sum,← mul_sum]
  apply (mul_le_mul_iff_right₀ (show (0:ℝ) < M by positivity)).mp
  rw [← grid_parseval]
  let T := transform M (band J (centered M x f g))
  have hz : T 0 = 0 := by
    have hc : transform M (band J (centered M x f g)) 0 =
        response M J 0 * transform M (centered M x f g) 0 :=
      band_invert hM (centered_period hM x f g) _ _
    rw [show T 0 = _ from hc,centered_zero f g (by omega : 2*x < M),mul_zero]
  change ∑ i ∈ range M, ‖T i‖^2 ≤ _
  rw [split_grid _ hm,hz,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_add]
  refine hu.trans ?_
  have hmx : (M:ℝ)^2 ≤ 9*(x:ℝ)^2*J := by
    have h1 : (M:ℝ) ≤ 3*x := by exact_mod_cast (show M ≤ 3*x by omega)
    have h2 : (1:ℝ) ≤ J := by exact_mod_cast hj
    exact (pow_le_pow_left₀ (by positivity) h1 2).trans
      ((le_of_eq (by ring : ((3:ℝ)*x)^2 = 9*x^2)).trans (le_mul_of_one_le_right (by positivity) h2))
  linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ 3*(M:ℝ)^2*x^2 by positivity),
    mul_le_mul_of_nonneg_left ht (show 0 ≤ 2*(M:ℝ)^4 by positivity),
    mul_le_mul_of_nonneg_right hmx (show 0 ≤ 2*(M:ℝ)^3*C^2 by positivity)]

end TupleTransfer.MeanSquare
