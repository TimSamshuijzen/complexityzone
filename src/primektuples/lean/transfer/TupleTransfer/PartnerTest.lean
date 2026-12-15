import TupleTransfer.PartnerRows

/-!
# An arithmetic obstruction to finiteness of any admissible pair

The threshold may depend on x. For each admitted threshold,
finiteness forces many first hits with no witness in their class.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {H : Finset ℕ} {x u y i n m h g p q : ℕ} {K B : ℝ}

def nearExceptions (H : Finset ℕ) (x : ℕ) (T : ℝ) :=
  exceptions H x (fifth x) (nearRoot x) (nearBuffer H fifth x) T

theorem partner_survival (ha : Admissible H) (hk : H.card = 2) :
    ∀ᶠ x in atTop, ∀ T : ℝ, 0 ≤ T → 2*T ≤ log (rootLog x) - 8 →
      nearExceptions H x T ≤ expectedStarts H x (fifth x) / 40 * exp (-(2*T)) →
      90 * nearBuffer H fifth x < roughCount H (nearRoot x) x := by
  have s := pair_start ha hk
  filter_upwards [s.segments,buffer_order s,(s.depth.grows s.ap).eventually (eventually_ge_atTop 2),
    s.ratio.eventually_le_const (pair_cost ha hk),rootLog_grows.eventually_gt_atTop 0,
    pair_survival_with_error ha hk] with x seg hb hu hl hr hs
  intro T ht hv he
  apply hs _ hv
  have hp : 0 < nearBuffer H fifth x := div_pos seg.initial hr
  have hm := mul_le_mul_of_nonneg_left hl ht
  rw [mul_comm T 2] at hm
  exact le_trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg hm))
    (add_nonneg (Nat.cast_nonneg _) hp.le))
    ((partner_bound seg hu hb ht).trans (add_le_add_left he _))

theorem pairs_of_partners (ha : Admissible H) (hk : H.card = 2)
    (he : ∃ᶠ x in atTop, ∃ T : ℝ, 0 ≤ T ∧ 2*T ≤ log (rootLog x) - 8 ∧
      nearExceptions H x T ≤ expectedStarts H x (fifth x) / 40 * exp (-(2*T))) :
    InfinitelyManyPrimeTuples H := by
  apply pairs_of_buffer ha hk
  refine (he.and_eventually (partner_survival ha hk)).mono ?_
  rintro x ⟨⟨T,ht,hv,hc⟩,hs⟩
  exact hs T ht hv hc

theorem twins_of_partners
    (he : ∃ᶠ x in atTop, ∃ T : ℝ, 0 ≤ T ∧ 2*T ≤ log (rootLog x) - 8 ∧
      nearExceptions {0,2} x T ≤ expectedStarts {0,2} x (fifth x) / 40 * exp (-(2*T))) :
    InfinitelyManyPrimeTuples {0,2} :=
  pairs_of_partners twins_admissible (by decide) he

theorem forced_exceptions (ha : Admissible H) (hk : H.card = 2)
    (hf : ¬ InfinitelyManyPrimeTuples H) :
    ∀ᶠ x in atTop, ∀ T : ℝ, 0 ≤ T → 2*T ≤ log (rootLog x) - 8 →
      expectedStarts H x (fifth x) / 40 * exp (-(2*T)) < nearExceptions H x T := by
  have ht := mt (pairs_of_partners ha hk) hf
  rw [not_frequently] at ht
  exact ht.mono fun _ h T ht hv => lt_of_not_ge fun hc => h ⟨T,ht,hv,hc⟩

end
end TupleTransfer.Lower.Collision
