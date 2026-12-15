import TupleTransfer.AdaptiveCubic
import TupleTransfer.ProductCost

/-!
# Consequences for actual prime pairs

One percent of the observed fifth-root population is a sufficient
allowance in the restricted test. With all primes one may add all
local gains to the previous four percent allowance.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {H S I J : Finset ℕ} {x u v y i j n k : ℕ} {A M a b : ℝ}
variable {U V : ℕ → Finset ℕ}

theorem retained_formula (H : Finset ℕ) (x u v y h : ℕ) :
    retainedGap H x u v y h =
      pairReference (stages u v) (stages u y) (freq H) * roughCount H u x -
      (roughCount H u x - hitMoment H x u y 1 + retainedSum H x u v y h) := by
  unfold retainedGap
  linarith only [gap_identity H x u v y]

theorem fifth_to_pairs (ha : Admissible H) (hk : H.card = 2)
    {d c : ℝ} (hd : 0 < d) (hc : c < d * (3/4)) :
    ∀ᶠ x : ℕ in atTop, d * roughCount H (fifth x) x ≤ roughCount H x.sqrt x →
      c * prediction H ≤ normalized H x := by
  have hp := prediction_pos ha
  have he : mainTerm H (1/5) = (25/4) * prediction H := by
    rw [← half_main,mainTerm,mainTerm,hk]
    ring
  have ht := ((plus_one_density H fifth_depth (by norm_num)).const_mul (d*(3/25))).sub
    (rough_error_zero ha sqrt_depth (Eventually.of_forall fun _ => le_rfl))
  rw [sub_zero,he] at ht
  have hu : c * prediction H < d * (3/25) * (25/4 * prediction H) :=
    (mul_lt_mul_of_pos_right hc hp).trans_eq (by ring)
  filter_upwards [(pair_start ha hk).supply,ht.eventually_const_le hu] with x hs hv
  intro hh
  have hg := mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left hs hd.le).trans hh) (scale_nonneg H.card x)
  simp only [Pi.sub_apply,scaledRough] at hv
  rw [expectedStarts,mul_assoc d,mul_assoc (3/25:ℝ)] at hg
  linarith only [hg,hv]

theorem split_test (ha : Admissible H) (hk : H.card = 2) :
    ∀ᶠ x : ℕ in atTop, ∀ h, retainedGap H x (fifth x) (twoFifths x) x.sqrt h ≤
      roughCount H (fifth x) x / 100 →
      roughCount H (fifth x) x / 200 ≤ roughCount H x.sqrt x ∧
      prediction H / 300 ≤ normalized H x := by
  filter_upwards [split_order,split_pair_reference ha hk,
    fifth_to_pairs (d := 1/200) (c := 1/300) ha hk (by norm_num) (by norm_num)]
    with x ho hr ht
  intro h hw
  have hb := retained_bound H x h ho.1 ho.2
  have hl := mul_le_mul_of_nonneg_right hr
    (show 0 ≤ roughCount H (fifth x) x from Nat.cast_nonneg _)
  have he : roughCount H (fifth x) x / 200 ≤ roughCount H x.sqrt x := by
    linarith only [hb,hl,hw]
  exact ⟨he,by linarith only [ht (by linarith only [he])]⟩

theorem pairs_of_split (ha : Admissible H) (hk : H.card = 2)
    (hw : ∃ᶠ x : ℕ in atTop, ∃ h, retainedGap H x (fifth x) (twoFifths x) x.sqrt h ≤
      roughCount H (fifth x) x / 100) : PositiveLimsup H := by
  refine ⟨prediction H / 300,div_pos (prediction_pos ha) (by norm_num),
    (hw.and_eventually (split_test ha hk)).mono ?_⟩
  rintro x ⟨⟨h,hh⟩,ht⟩
  exact (ht h hh).2

theorem twins_of_split
    (hw : ∃ᶠ x : ℕ in atTop, retainedGap {0,2} x (fifth x) (twoFifths x) x.sqrt 0 ≤
      roughCount {0,2} (fifth x) x / 100) : InfinitelyManyPrimeTuples {0,2} :=
  (pairs_of_split twins_admissible (by decide) (hw.mono fun _ h => ⟨0,h⟩)).infinite

theorem pairs_of_adaptive (ha : Admissible H) (hk : H.card = 2)
    (hw : ∃ᶠ x : ℕ in atTop, cubicGap H x (fifth x) x.sqrt ≤
      roughCount H (fifth x) x / 25 + combinedGain H x (fifth x) x.sqrt) :
    PositiveLimsup H := by
  have ht := fifth_to_pairs (d := 1/80) (c := 1/110) ha hk (by norm_num) (by norm_num)
  refine ⟨1/110 * prediction H,mul_pos (by norm_num) (prediction_pos ha),
    (hw.and_eventually ((pair_adaptive_test ha hk).and ht)).mono ?_⟩
  exact fun _ hh => hh.2.2 (by linarith only [hh.2.1 hh.1])

end
end TupleTransfer.Lower.Collision
