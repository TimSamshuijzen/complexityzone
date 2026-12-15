import TupleTransfer.ExchangeTest
import TupleTransfer.ExchangeUpper

/-!
# An unconditional upper bound at the incomplete cutoff

Each offset is compared separately. This preserves the coefficient
one in front of log √log x in every dimension.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {H : Finset ℕ} {x u y i n m h g p q : ℕ} {K B : ℝ}
variable {d α γ c : ℝ} {z Y : ℕ → ℕ} {b t : ℕ → ℝ}

theorem overhead_limit (s : Start H z α K d) :
    Tendsto (fun x => overhead H x (z x)) atTop (𝓝 (7 + 2 * (H.card:ℝ)^2 * (1/α))) :=
  ((factor_limit s).const_mul (2 * (H.card:ℝ)^2)).const_add 7

theorem upper_near (s : Start H z α K d) :
    ∃ C : ℝ, ∀ᶠ x in atTop, nearExchange H z x ≤ log (rootLog x) + C := by
  let L := 7 + 2 * (H.card:ℝ)^2 * (1/α)
  let A := Depth.upperFactor H
  have ha : 1 ≤ A := Depth.upperFactor_ge H
  refine ⟨log (A+1) + (remainder L + 1),?_⟩
  have hr : Tendsto (fun x => remainder (overhead H x (z x))) atTop (𝓝 (remainder L)) :=
    ((overhead_limit s).add_const 1).mul ((overhead_limit s).add_const 2)
  filter_upwards [s.segments,(s.depth.grows s.ap).eventually (eventually_ge_atTop 2),
    buffer_order s,rootLog_grows.eventually_ge_atTop 1,
    hr.eventually_le_const (lt_add_of_pos_right _ zero_lt_one)] with x seg hu hb ht hh
  let B := nearBuffer H z x
  let M := expectedStarts H x (z x)
  have hp := zero_lt_one.trans_le ht
  have hm : 0 < M := seg.initial
  have hv : 0 < B := div_pos hm hp
  have hg : B ≤ M := div_le_self hm.le ht
  have hs : roughCount H (z x) x ≤ A * M :=
    rough_upper s.adm ((seg.order.trans seg.stop).trans (Nat.sqrt_le_self x))
  have hl := log_le_log (add_pos_of_nonneg_of_pos (show 0 ≤ roughCount H (z x) x from
    Nat.cast_nonneg _) hv) (show roughCount H (z x) x + B ≤ (A+1)*M by linarith)
  rw [log_mul (by linarith : A+1 ≠ 0) hm.ne'] at hl
  have hw := log_le_log hv (show B ≤ roughCount H (nearRoot x) x + B from
    le_add_of_nonneg_left (Nat.cast_nonneg _))
  have he : log B = log M - log (rootLog x) := log_div hm.ne' hp.ne'
  refine (exchange_upper seg hu hb).trans ?_
  change log (roughCount H (z x) x + B) - log (roughCount H (nearRoot x) x + B) + _ ≤ _
  linarith only [hl,hw,he,hh]

theorem finite_near_limit (s : Start H z α K d) (hf : ¬ InfinitelyManyPrimeTuples H) :
    Tendsto (fun x => nearExchange H z x / log (log x)) atTop (𝓝 (1/2)) := by
  obtain ⟨C,hC⟩ := upper_near s
  have ht := tendsto_log_atTop.comp Mertens.log_grows
  have hu := (ht.const_div_atTop C).const_add (1/2)
  rw [add_zero] at hu
  refine tendsto_order.mpr ⟨fun b hb => ?_,fun b hb => ?_⟩
  · have hh := mt (of_near_exchange s hb) hf
    rw [not_frequently] at hh
    filter_upwards [hh,ht.eventually_gt_atTop 0] with x hx hp
    exact (lt_div_iff₀ hp).mpr (not_le.mp hx)
  filter_upwards [hC,ht.eventually_gt_atTop 0,hu.eventually_lt_const hb,
    Mertens.log_grows.eventually_gt_atTop 0] with x hx hp he hl
  change 0 < log (log x) at hp
  change 1/2 + C / log (log x) < b at he
  refine lt_of_le_of_lt (div_le_div_of_nonneg_right hx hp.le) ?_
  rw [rootLog,log_sqrt hl.le,add_div,div_right_comm,div_self hp.ne']
  exact he

end
end TupleTransfer.Lower.Collision
