import TupleTransfer.CubicReference
import TupleTransfer.ProfileDensity

/-!
# A single signed estimate on the fifth-root sieve

The reference margin is at least 5.25 percent. Allow four percent
in the signed discrepancy, leaving one eightieth of the *actual*
fifth-root population at the square root.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {H : Finset ℕ} {x u y i n m h g p q : ℕ} {K B : ℝ}
variable {d α γ c : ℝ} {z Y : ℕ → ℕ} {b t : ℕ → ℝ}
variable {w a l : ℕ} {E T δ : ℝ}

theorem pair_cubic_bound (ha : Admissible H) (hk : H.card = 2) :
    ∀ᶠ x : ℕ in atTop, (21/400) * roughCount H (fifth x) x ≤
      roughCount H x.sqrt x + cubicGap H x (fifth x) x.sqrt := by
  filter_upwards [pair_reference ha hk,segments_to (pair_start ha hk) sqrt_depth
    (Eventually.of_forall fun _ => le_rfl)] with x he seg
  exact (mul_le_mul_of_nonneg_right (by linarith only [he])
    (show 0 ≤ roughCount H (fifth x) x from Nat.cast_nonneg _)).trans
    (intersection_bound H x seg.order)

theorem pair_cubic_test (ha : Admissible H) (hk : H.card = 2) :
    ∀ᶠ x : ℕ in atTop, cubicGap H x (fifth x) x.sqrt ≤ roughCount H (fifth x) x / 25 →
      roughCount H (fifth x) x / 80 ≤ roughCount H x.sqrt x ∧
      prediction H / 110 ≤ normalized H x := by
  have hp := prediction_pos ha
  have he : mainTerm H (1/5) = (25/4) * prediction H := by
    rw [← half_main,mainTerm,mainTerm,hk]
    ring
  have ht := ((plus_one_density H fifth_depth (by norm_num)).const_mul (3/2000)).sub
    (rough_error_zero ha sqrt_depth (Eventually.of_forall fun _ => le_rfl))
  rw [sub_zero,he] at ht
  filter_upwards [pair_cubic_bound ha hk,(pair_start ha hk).supply,ht.eventually_const_le
    (by linarith : prediction H / 110 < 3/2000 * (25/4 * prediction H))] with x hx hs hv
  intro hw
  have hh : roughCount H (fifth x) x / 80 ≤ roughCount H x.sqrt x := by linarith only [hx,hw]
  refine ⟨hh,?_⟩
  have hg : (3/2000) * expectedStarts H x (fifth x) ≤ roughCount H x.sqrt x := by
    linarith only [hh,hs]
  have hu := mul_le_mul_of_nonneg_right hg (scale_nonneg H.card x)
  simp only [Pi.sub_apply,scaledRough] at hv
  rw [expectedStarts,mul_assoc (3/2000:ℝ)] at hu
  linarith only [hu,hv]

theorem pairs_of_cubic (ha : Admissible H) (hk : H.card = 2)
    (hw : ∃ᶠ x : ℕ in atTop, cubicGap H x (fifth x) x.sqrt ≤ roughCount H (fifth x) x / 25) :
    PositiveLimsup H :=
  ⟨prediction H / 110,div_pos (prediction_pos ha) (by norm_num),
    (hw.and_eventually (pair_cubic_test ha hk)).mono fun _ hx => (hx.2 hx.1).2⟩

theorem twins_of_cubic
    (hw : ∃ᶠ x : ℕ in atTop, cubicGap {0,2} x (fifth x) x.sqrt ≤
      roughCount {0,2} (fifth x) x / 25) :
    InfinitelyManyPrimeTuples {0,2} :=
  (pairs_of_cubic twins_admissible (by decide) hw).infinite

end
end TupleTransfer.Lower.Collision
