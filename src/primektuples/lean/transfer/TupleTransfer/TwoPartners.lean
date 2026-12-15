import TupleTransfer.WitnessMargin

/-!
# A fixed threshold of two

For all large x the final survivors and charged starts together
exceed 3/1000 of the initial full-period prediction.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {H : Finset ℕ} {x u y i n m h g p q : ℕ} {K B : ℝ}
variable {w a l : ℕ} {E T δ : ℝ}

theorem two_partner_mass (ha : Admissible H) (hk : H.card = 2) :
    ∀ᶠ x in atTop, (3/1000) * expectedStarts H x (fifth x) <
      roughCount H (nearRoot x) x + nearExceptions H x 2 := by
  have s := pair_start ha hk
  have hp := prediction_pos ha
  have he : mainTerm H (1/5) / prediction H = 25/4 := by
    apply (div_eq_iff hp.ne').mpr
    rw [← half_main,mainTerm,mainTerm,hk]
    ring
  have ht := ((s.ratio.const_mul 2).neg.rexp.const_mul (3/25)).sub
    (rootLog_grows.const_div_atTop 3)
  rw [he,sub_zero,exp_neg,two_mul,exp_add,exp_log (by norm_num : (0:ℝ) < 25/4)] at ht
  filter_upwards [s.segments,s.supply,precision_eventually s zero_lt_one,
    s.ratio.eventually_le_const (pair_cost ha hk),rootLog_grows.eventually_gt_atTop 0,
    ht.eventually_const_lt (show (3:ℝ)/1000 < 3/25 * (25/4 * (25/4))⁻¹ by norm_num)]
    with x seg hs acc hl hr hv
  rw [one_mul] at acc
  have hb : 0 < nearBuffer H fifth x := div_pos seg.initial hr
  have hn := precise_witness_bound seg acc hb (by norm_num : (0:ℝ) ≤ 2)
  have hg := mul_le_mul_of_nonneg_right (hs.trans (le_add_of_nonneg_right hb.le))
    (exp_pos (-(2 * (log (rho H (fifth x)) - log (rho H (nearRoot x)))))).le
  have hm := mul_lt_mul_of_pos_right hv seg.initial
  rw [sub_mul,show 3 / rootLog x * expectedStarts H x (fifth x) =
    3 * (expectedStarts H x (fifth x) / rootLog x) by ring] at hm
  have hh := mul_le_mul_of_nonneg_left hl hb.le
  unfold nearExceptions
  unfold nearBuffer at *
  linarith only [hm,hg.trans hn,hh]

theorem two_partner_test (ha : Admissible H) (hk : H.card = 2) :
    ∀ᶠ x in atTop, nearExceptions H x 2 ≤ expectedStarts H x (fifth x) / 1000 →
      expectedStarts H x (fifth x) / 500 < roughCount H (nearRoot x) x ∧
      prediction H / 100 ≤ normalized H x := by
  have s := pair_start ha hk
  have hp := prediction_pos ha
  have he : mainTerm H (1/5) = (25/4) * prediction H := by
    rw [← half_main,mainTerm,mainTerm,hk]
    ring
  have ht := (((plus_one_density H s.depth s.ap).const_mul (1/500)).sub s.near_sub)
  rw [sub_zero,he] at ht
  filter_upwards [two_partner_mass ha hk,ht.eventually_const_le
    (by linarith : prediction H / 100 < 1/500 * (25/4 * prediction H))] with x hx hv
  intro hw
  have hs : (1/500) * expectedStarts H x (fifth x) < roughCount H (nearRoot x) x := by
    linarith only [hx,hw]
  refine ⟨by linarith only [hs],?_⟩
  have hg := mul_le_mul_of_nonneg_right hs.le (scale_nonneg H.card x)
  simp only [Pi.sub_apply,scaledRough] at hv
  rw [expectedStarts,mul_assoc (1/500:ℝ)] at hg
  linarith only [hg,hv]

theorem pairs_of_two (ha : Admissible H) (hk : H.card = 2)
    (hw : ∃ᶠ x in atTop, nearExceptions H x 2 ≤ expectedStarts H x (fifth x) / 1000) :
    PositiveLimsup H :=
  ⟨prediction H / 100,div_pos (prediction_pos ha) (by norm_num),
    (hw.and_eventually (two_partner_test ha hk)).mono fun _ hx => (hx.2 hx.1).2⟩

theorem twins_of_two
    (hw : ∃ᶠ x in atTop, nearExceptions {0,2} x 2 ≤ expectedStarts {0,2} x (fifth x) / 1000) :
    InfinitelyManyPrimeTuples {0,2} :=
  (pairs_of_two twins_admissible (by decide) hw).infinite

end
end TupleTransfer.Lower.Collision
