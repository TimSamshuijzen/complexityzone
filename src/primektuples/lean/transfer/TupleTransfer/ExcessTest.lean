import TupleTransfer.WeightedExcess
import TupleTransfer.CollisionTest
import TupleTransfer.ProfileDensity

/-!
# A sufficient excess bound at the prime scale

Normalize everything by the expected population at the *end* of
the sieve. This also covers any cutoff of logarithmic depth 1/2
below the square root.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {H : Finset ℕ} {x u y i n m h g p q : ℕ} {K B : ℝ}
variable {d α γ c : ℝ} {z Y : ℕ → ℕ} {b t : ℕ → ℝ}
variable {w a l : ℕ} {E T δ : ℝ}

theorem excess_supply (s : Start H z α K d) (hy : LogDepth Y (1/2))
    (hs : ∀ᶠ x in atTop, Y x ≤ x.sqrt)
    (hc : 0 < c) (hlim : c < d * (prediction H / mainTerm H α)) :
    ∀ᶠ x in atTop, c * expectedStarts H x (Y x) <
      roughCount H (Y x) x + weightedExcess H x (z x) (Y x) := by
  have hp := div_pos (main_pos s.adm s.ap) (prediction_pos s.adm)
  have hl := cost_limit s hy
  have ht : Tendsto (fun x => rho H (z x) / rho H (Y x)) atTop
      (𝓝 (mainTerm H α / prediction H)) := by
    have hh := hl.rexp
    rw [logCost,exp_log hp] at hh
    refine hh.congr' (Eventually.of_forall fun x => ?_)
    rw [← log_div (rho_pos s.adm _).ne' (rho_pos s.adm _).ne',
      exp_log (div_pos (rho_pos s.adm _) (rho_pos s.adm _))]
  have hi := ht.inv₀ hp.ne'
  simp only [inv_div] at hi
  have he := ((hi.pow 2).sub (s.mesh_zero.mul hl)).mul (ht.const_mul d)
  rw [zero_mul,sub_zero,show (prediction H / mainTerm H α)^2 * (d * (mainTerm H α / prediction H))
    = d * (prediction H / mainTerm H α) by
      have := prediction_pos s.adm
      have := main_pos s.adm s.ap
      field_simp
      ring] at he
  filter_upwards [segments_to s hy hs,s.supply,he.eventually_const_lt hlim] with x seg hh hv
  let r := (rho H (Y x) / rho H (z x))^2 -
    mesh H (z x) * (log (rho H (z x)) - log (rho H (Y x)))
  have hp' := rho_pos s.adm (Y x)
  have hz := rho_pos s.adm (z x)
  change c < r * (d * (rho H (z x) / rho H (Y x))) at hv
  have hr := pos_of_mul_pos_left (hc.trans hv) (mul_pos s.dp (div_pos hz hp')).le
  have hm : 0 < expectedStarts H x (Y x) := mul_pos (by positivity) hp'
  refine (mul_lt_mul_of_pos_right hv hm).trans_le (le_trans ?_ (excess_bound seg))
  rw [mul_assoc r,show d * (rho H (z x) / rho H (Y x)) * expectedStarts H x (Y x) =
    d * expectedStarts H x (z x) by unfold expectedStarts; field_simp; ring]
  exact mul_le_mul_of_nonneg_left hh hr.le

theorem pair_excess_supply (ha : Admissible H) (hk : H.card = 2) :
    ∀ᶠ x : ℕ in atTop, (43/500) * expectedStarts H x x.sqrt <
      roughCount H x.sqrt x + weightedExcess H x (earlyCut x) x.sqrt := by
  have he : prediction H / mainTerm H (1617/10000) = (1617/5000)^2 := by
    apply (div_eq_iff (main_pos ha (by norm_num)).ne').mpr
    rw [← half_main,mainTerm,mainTerm,hk]
    ring
  exact excess_supply (early_start ha hk) sqrt_depth (Eventually.of_forall fun _ => le_rfl)
    (by norm_num) (by rw [he]; norm_num)

theorem pair_excess_test (ha : Admissible H) (hk : H.card = 2) :
    ∀ᶠ x : ℕ in atTop, weightedExcess H x (earlyCut x) x.sqrt ≤
      (3/40) * expectedStarts H x x.sqrt →
      (11/1000) * expectedStarts H x x.sqrt < roughCount H x.sqrt x ∧
      prediction H / 100 ≤ normalized H x := by
  have hp := prediction_pos ha
  have ht := ((plus_one_density H sqrt_depth (by norm_num)).const_mul (11/1000)).sub
    (rough_error_zero ha sqrt_depth (Eventually.of_forall fun _ => le_rfl))
  rw [sub_zero,half_main] at ht
  filter_upwards [pair_excess_supply ha hk,ht.eventually_const_le
    (by linarith : prediction H / 100 < 11/1000 * prediction H)] with x hx hv
  intro hw
  have he : (11/1000) * expectedStarts H x x.sqrt < roughCount H x.sqrt x := by
    linarith only [hx,hw]
  refine ⟨he,?_⟩
  have hg := mul_le_mul_of_nonneg_right he.le (scale_nonneg H.card x)
  simp only [Pi.sub_apply,scaledRough] at hv
  rw [expectedStarts,mul_assoc (11/1000:ℝ)] at hg
  linarith only [hg,hv]

theorem pairs_of_excess (ha : Admissible H) (hk : H.card = 2)
    (hw : ∃ᶠ x : ℕ in atTop, weightedExcess H x (earlyCut x) x.sqrt ≤
      (3/40) * expectedStarts H x x.sqrt) :
    PositiveLimsup H :=
  ⟨prediction H / 100,div_pos (prediction_pos ha) (by norm_num),
    (hw.and_eventually (pair_excess_test ha hk)).mono fun _ hx => (hx.2 hx.1).2⟩

theorem twins_of_excess
    (hw : ∃ᶠ x : ℕ in atTop, weightedExcess {0,2} x (earlyCut x) x.sqrt ≤
      (3/40) * expectedStarts {0,2} x x.sqrt) :
    InfinitelyManyPrimeTuples {0,2} :=
  (pairs_of_excess twins_admissible (by decide) hw).infinite

end
end TupleTransfer.Lower.Collision
