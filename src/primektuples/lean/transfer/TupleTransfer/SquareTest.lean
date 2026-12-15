import TupleTransfer.SquareSurvival

/-!
# An explicit threshold-two tolerance for pairs

The hypothesis is a bound on a sum weighted by the actual population
after each deletion. It allows a nonempty exceptional set.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower

noncomputable section

variable {H : Finset ℕ} {x u y i : ℕ} {K d A B b : ℝ}
variable {a q : ℕ → ℝ} {N T : ℕ} {c α : ℝ} {z : ℕ → ℕ}

theorem Start.square_test (s : Start H z α K d) {w : ℝ}
    (hl : (mainTerm H α / prediction H) * c^2 + 2*K*w <
      (prediction H / mainTerm H α)^3 * d^2) :
    ∀ᶠ x in atTop, tailRatio H x (z x) (nearRoot x) 2 ≤ w →
      c * expectedStarts H x (z x) < roughCount H (nearRoot x) x := by
  have hp := div_pos (main_pos s.adm s.ap) (prediction_pos s.adm)
  have he : Tendsto (fun x => rho H (z x) / rho H (nearRoot x)) atTop
      (𝓝 (mainTerm H α / prediction H)) := by
    have hh := s.ratio.rexp
    rw [exp_log hp] at hh
    refine hh.congr' (Eventually.of_forall fun x => ?_)
    rw [← log_div (rho_pos s.adm _).ne' (rho_pos s.adm _).ne',
      exp_log (div_pos (rho_pos s.adm _) (rho_pos s.adm _))]
  have hi := he.inv₀ hp.ne'
  simp only [inv_div] at hi
  have hm := (((s.mesh_zero.const_mul (K^2)).mul s.ratio).const_add (2*K*w))
  rw [mul_zero,zero_mul,add_zero] at hm
  obtain ⟨b,hb,hb'⟩ := exists_between hl
  have hh := ((he.mul_const (c^2)).add hm).eventually_lt_const hb
  have ht := ((hi.pow 3).mul_const (d^2)).eventually_const_lt hb'
  filter_upwards [s.segments,s.supply,hh,ht] with x seg hs h₁ h₂
  intro hw
  by_contra! h
  have hv : finalFraction H x (z x) (nearRoot x) ≤ c := (div_le_iff₀ seg.initial).mpr h
  have hn : 0 ≤ finalFraction H x (z x) (nearRoot x) :=
    div_nonneg (Nat.cast_nonneg _) seg.initial.le
  have hg := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn hv 2)
    (div_nonneg (rho_nonneg H (z x)) (rho_nonneg H (nearRoot x)))
  have hu := mul_le_mul_of_nonneg_left hw (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) s.kp.le)
  have hj := seg.square_survival s.dp.le hs
  linarith only [h₁,h₂,hg,hu,hj]

theorem pair_square_test (ha : Admissible H) (hk : H.card = 2) :
    ∀ᶠ x in atTop, tailRatio H x (fifth x) (nearRoot x) 2 ≤ 1/2000000 →
      (1/700) * expectedStarts H x (fifth x) < roughCount H (nearRoot x) x ∧
      exceptionalMass H x (fifth x) (nearRoot x) 2 ≤ 7/40000 ∧
      prediction H / 120 ≤ normalized H x := by
  have s := pair_start ha hk
  have hp := prediction_pos ha
  have he : mainTerm H (1/5) = (25/4) * prediction H := by
    rw [← half_main,mainTerm,mainTerm,hk]
    ring
  have hl : mainTerm H (1/5) / prediction H = 25/4 := (div_eq_iff hp.ne').mpr he
  have hr : prediction H / mainTerm H (1/5) = 4/25 := by
    rw [← inv_div,hl]
    norm_num
  have hh := s.square_test (w := 1/2000000) (c := 1/700)
    (by rw [hl,hr]; norm_num)
  have ht := (((plus_one_density H s.depth s.ap).const_mul (1/700)).sub s.near_sub)
  rw [sub_zero,he] at ht
  filter_upwards [hh,s.segments,ht.eventually_const_le
    (by linarith : prediction H / 120 < 1/700 * (25/4 * prediction H))] with x hx seg hv
  intro hw
  have hs := hx hw
  have hu := (seg.unweight hs.le 2).trans hw
  rw [hk,Nat.cast_ofNat] at hu
  refine ⟨hs,by linarith only [hu],?_⟩
  have hg := mul_le_mul_of_nonneg_right hs.le (scale_nonneg H.card x)
  simp only [Pi.sub_apply,scaledRough] at hv
  rw [expectedStarts,mul_assoc (1/700:ℝ)] at hg
  linarith only [hg,hv]

theorem pairs_of_square (ha : Admissible H) (hk : H.card = 2)
    (hw : ∃ᶠ x in atTop, tailRatio H x (fifth x) (nearRoot x) 2 ≤ 1/2000000) :
    PositiveLimsup H :=
  ⟨prediction H / 120,div_pos (prediction_pos ha) (by norm_num),
    (hw.and_eventually (pair_square_test ha hk)).mono fun _ hx => (hx.2 hx.1).2.2⟩

theorem twins_of_square
    (hw : ∃ᶠ x in atTop, tailRatio {0,2} x (fifth x) (nearRoot x) 2 ≤ 1/2000000) :
    InfinitelyManyPrimeTuples {0,2} :=
  (pairs_of_square twins_admissible (by decide) hw).infinite

end
end TupleTransfer.Lower
