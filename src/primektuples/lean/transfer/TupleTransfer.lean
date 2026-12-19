import TupleTransfer.Grid
import TupleTransfer.DyadicTails
import TupleTransfer.SquareTest
import TupleTransfer.TwoPartners
import TupleTransfer.ExcessTest
import TupleTransfer.DegreeBarrier
import TupleTransfer.ForcedGap
import TupleTransfer.ConditionedTest
import TupleTransfer.ProductGain
import TupleTransfer.MixedEstimate
import TupleTransfer.TwinAdmissible
import TupleTransfer.ReflectedTail
import TupleTransfer.SixProducts
import TupleTransfer.SixPenalty
import TupleTransfer.SharedTest
import TupleTransfer.QuotientSweep
import TupleTransfer.MarginBonus
import TupleTransfer.RichertPairs
import TupleTransfer.RichertTuples
import TupleTransfer.ShortGaps
import TupleTransfer.ManyGaps
import TupleTransfer.ConsecutiveGaps
import TupleTransfer.SignedDivisors

/-!
# Transfer from Multisets to BitstringSieve

Check every public and private declaration in the new namespace together
with its transitive dependencies, including the imported analytic work.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let names : Array Name := env.constants.fold (fun acc n _ =>
    let userName := privateToUserName n
    if (`TupleTransfer).isPrefixOf userName && !userName.isInternal then acc.push n else acc) #[]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : CollectAxioms.State := {}
  let mut count := 0
  for n in names do
    if let some (.thmInfo _) := env.find? n then
      count := count + 1
    let (_, next) := ((CollectAxioms.collect n).run env).run checked
    checked := next
    let bad := checked.axioms.filter fun a => !allowed.contains a
    unless bad.isEmpty do
      throwError "Unexpected axioms in {n}: {bad}"
  logInfo m!"AUDIT: {count} theorem declarations checked, including equation lemmas. Only standard axioms used."

#print axioms TupleTransfer.averaged_hardyLittlewood
#print axioms TupleTransfer.hardyLittlewood_singleton
#print axioms TupleTransfer.hardyLittlewood_iff_correction
#print axioms TupleTransfer.windowSupply_of_correction
#print axioms TupleTransfer.shifted_twins

#print axioms TupleTransfer.grid_log_per_twin
#print axioms TupleTransfer.twins_iff_grid

#print axioms TupleTransfer.Mertens.product_limit
#print axioms TupleTransfer.hardyLittlewood_iff_averageWindowRatio
#print axioms TupleTransfer.singleton_average
#print axioms TupleTransfer.singleton_not_representative
#print axioms TupleTransfer.hardyLittlewood_iff_fixed_powers
#print axioms TupleTransfer.rough_error_zero
#print axioms TupleTransfer.infinitelyMany_of_nearRoot

#print axioms TupleTransfer.Lower.fixed_pattern_lower
#print axioms TupleTransfer.Lower.PairTable.certificate
#print axioms TupleTransfer.Lower.pair_lower
#print axioms TupleTransfer.Lower.pair_fifth
#print axioms TupleTransfer.Lower.strictFifth_depth
#print axioms TupleTransfer.Lower.prediction_grows
#print axioms TupleTransfer.Lower.almost_lower
#print axioms TupleTransfer.Lower.infinitelyMany_four_factors
#print axioms TupleTransfer.Lower.infinitelyMany_bounded_factors
#print axioms TupleTransfer.Lower.Richert.Tuples.row_upper
#print axioms TupleTransfer.Lower.Richert.Tuples.cost
#print axioms TupleTransfer.Lower.Richert.Tuples.count
#print axioms TupleTransfer.Lower.Richert.Tuples.infinitelyMany_squarefree_product
#print axioms TupleTransfer.Lower.Richert.Tuples.infinitelyMany
#print axioms TupleTransfer.Lower.Richert.count
#print axioms TupleTransfer.Lower.Richert.infinitelyMany_three_factors
#print axioms TupleTransfer.ShortGaps.finite
#print axioms TupleTransfer.ShortGaps.lower
#print axioms TupleTransfer.ShortGaps.uniform_upper
#print axioms TupleTransfer.ShortGaps.factor_second
#print axioms TupleTransfer.ShortGaps.score_second
#print axioms TupleTransfer.ShortGaps.count_of_mass
#print axioms TupleTransfer.ShortGaps.count_of_mean
#print axioms TupleTransfer.ShortGaps.many
#print axioms TupleTransfer.ShortGaps.many_log
#print axioms TupleTransfer.ShortGaps.many_two_log
#print axioms TupleTransfer.ShortGaps.next_finite
#print axioms TupleTransfer.ShortGaps.next_lower
#print axioms TupleTransfer.ShortGaps.many_next
#print axioms TupleTransfer.ShortGaps.many_next_log
#print axioms TupleTransfer.ShortGaps.many_next_two_log
#print axioms TupleTransfer.FixedGap.exact_dyadic
#print axioms TupleTransfer.FixedGap.dyadic_estimate
#print axioms TupleTransfer.FixedGap.twins
#print axioms TupleTransfer.Lower.twins_lower
#print axioms TupleTransfer.Lower.pair_loss
#print axioms TupleTransfer.Lower.pairs_of_nearRoot
#print axioms TupleTransfer.Lower.tuples_of_nearRoot

#print axioms TupleTransfer.Lower.survivor_lower
#print axioms TupleTransfer.Lower.pair_survival
#print axioms TupleTransfer.Lower.pairs_of_rare
#print axioms TupleTransfer.Lower.persistent_loss
#print axioms TupleTransfer.Lower.tuples_of_rare

#print axioms TupleTransfer.Lower.Start.loss_bounds
#print axioms TupleTransfer.Lower.Segment.high_level
#print axioms TupleTransfer.Lower.Start.of_middle
#print axioms TupleTransfer.Lower.Start.persistent_if_finite
#print axioms TupleTransfer.Lower.Start.positive_iff_critical
#print axioms TupleTransfer.Lower.pair_initial_empty
#print axioms TupleTransfer.Lower.pair_interior_iff
#print axioms TupleTransfer.Lower.tuples_interior_iff
#print axioms TupleTransfer.Lower.twins_of_interior

#print axioms TupleTransfer.Lower.Segment.weighted_envelope
#print axioms TupleTransfer.Lower.Segment.weighted_transfer
#print axioms TupleTransfer.Lower.Start.positive_iff_sparse
#print axioms TupleTransfer.Lower.Start.positive_iff_series
#print axioms TupleTransfer.Lower.Model.extinction_iff
#print axioms TupleTransfer.Lower.tuples_model_iff
#print axioms TupleTransfer.Lower.pairs_model_iff
#print axioms TupleTransfer.Lower.tuples_weighted_iff
#print axioms TupleTransfer.Lower.twins_of_weighted
#print axioms TupleTransfer.Lower.Segment.square_survival
#print axioms TupleTransfer.Lower.pair_square_test
#print axioms TupleTransfer.Lower.twins_of_square
#print axioms TupleTransfer.Lower.Collision.separated
#print axioms TupleTransfer.Lower.Collision.shared_bound
#print axioms TupleTransfer.Lower.Collision.log_bound
#print axioms TupleTransfer.Lower.Collision.twins_of_collisions
#print axioms TupleTransfer.Lower.Collision.pair_full_count
#print axioms TupleTransfer.Lower.Collision.replacement_survives
#print axioms TupleTransfer.Lower.Collision.replacement_lower
#print axioms TupleTransfer.Lower.Collision.exchange_bound
#print axioms TupleTransfer.Lower.Collision.exchange_upper
#print axioms TupleTransfer.Lower.Collision.finite_near_limit
#print axioms TupleTransfer.Lower.Collision.tuples_of_exchange
#print axioms TupleTransfer.Lower.Collision.pair_exchange_survival
#print axioms TupleTransfer.Lower.Collision.twins_of_saving
#print axioms TupleTransfer.Lower.Collision.pair_finite_window
#print axioms TupleTransfer.Lower.Collision.one_witness
#print axioms TupleTransfer.Lower.Collision.partner_bound
#print axioms TupleTransfer.Lower.Collision.twins_of_partners
#print axioms TupleTransfer.Lower.Collision.forced_exceptions
#print axioms TupleTransfer.Lower.Collision.precision_eventually
#print axioms TupleTransfer.Lower.Collision.near_tail_ceiling
#print axioms TupleTransfer.Lower.Collision.fifth_rows
#print axioms TupleTransfer.Lower.Collision.pair_extended
#print axioms TupleTransfer.Lower.Collision.pair_tail_ceiling
#print axioms TupleTransfer.Lower.Collision.later_only
#print axioms TupleTransfer.Lower.Collision.exchange_limit
#print axioms TupleTransfer.Lower.Collision.twins_of_six
#print axioms TupleTransfer.Lower.Collision.sharp_obstruction
#print axioms TupleTransfer.Lower.Collision.two_partner_mass
#print axioms TupleTransfer.Lower.Collision.two_partner_test
#print axioms TupleTransfer.Lower.Collision.twins_of_two
#print axioms TupleTransfer.Lower.Collision.pair_concentration
#print axioms TupleTransfer.Lower.Collision.early_excess
#print axioms TupleTransfer.Lower.Collision.excess_bound
#print axioms TupleTransfer.Lower.Collision.pair_excess_supply
#print axioms TupleTransfer.Lower.Collision.twins_of_excess
#print axioms TupleTransfer.Lower.Collision.cubic_sieve
#print axioms TupleTransfer.Lower.Collision.intersection_bound
#print axioms TupleTransfer.Lower.Collision.pair_degree_barrier
#print axioms TupleTransfer.Lower.Collision.pair_cubic_test
#print axioms TupleTransfer.Lower.Collision.twins_of_cubic
#print axioms TupleTransfer.Lower.Collision.reference_moment_limit
#print axioms TupleTransfer.Lower.Collision.forced_gap
#print axioms TupleTransfer.Lower.Collision.tuples_of_gap
#print axioms TupleTransfer.Lower.Collision.bestLine_optimal
#print axioms TupleTransfer.Lower.Collision.conditional_thirds
#print axioms TupleTransfer.Lower.Collision.pair_balance
#print axioms TupleTransfer.Lower.Collision.full_gap
#print axioms TupleTransfer.Lower.Collision.pairs_of_adaptive
#print axioms TupleTransfer.Lower.Collision.split_pair_reference
#print axioms TupleTransfer.Lower.Collision.retained_sieve
#print axioms TupleTransfer.Lower.Collision.pair_modulus
#print axioms TupleTransfer.Lower.Collision.retained_slack
#print axioms TupleTransfer.Lower.Collision.split_test
#print axioms TupleTransfer.Lower.Collision.twins_of_split
#print axioms TupleTransfer.Lower.Collision.power_gain
#print axioms TupleTransfer.Lower.Collision.product_gain_bounds
#print axioms TupleTransfer.Lower.Collision.twins_of_products
#print axioms TupleTransfer.Lower.Collision.tail_88
#print axioms TupleTransfer.Lower.Collision.tail_90
#print axioms TupleTransfer.Lower.Collision.mixed_uniform
#print axioms TupleTransfer.Lower.Collision.twins_of_mixed
#print axioms TupleTransfer.Lower.Collision.rhoTwo_iff
#print axioms TupleTransfer.Lower.Collision.rhoTwo_stable
#print axioms TupleTransfer.Lower.Collision.folded_count
#print axioms TupleTransfer.Lower.Collision.three_slots
#print axioms TupleTransfer.Lower.Collision.mixed_log
#print axioms TupleTransfer.Lower.Collision.mixed_sandwich
#print axioms TupleTransfer.Lower.Collision.tail_six
#print axioms TupleTransfer.Lower.Collision.reflected_tail
#print axioms TupleTransfer.Lower.Collision.twins_of_reflected
#print axioms TupleTransfer.Lower.Collision.six_products
#print axioms TupleTransfer.Lower.Collision.six_pattern
#print axioms TupleTransfer.Lower.Collision.second_twelfth
#print axioms TupleTransfer.Lower.Collision.sharing_sieve
#print axioms TupleTransfer.Lower.Collision.shared_tail_bound
#print axioms TupleTransfer.Lower.Collision.short_survival
#print axioms TupleTransfer.Lower.Collision.twins_of_quarter
#print axioms TupleTransfer.Lower.Collision.twins_of_shared_mixed
#print axioms TupleTransfer.Lower.Collision.quotient_step
#print axioms TupleTransfer.Lower.Collision.quotient_counts
#print axioms TupleTransfer.Lower.Collision.MarkedMember.one_iff
#print axioms TupleTransfer.Lower.Collision.MarkedMember.three_iff
#print axioms TupleTransfer.Lower.Collision.marginal_bounds
#print axioms TupleTransfer.Lower.Collision.marginal_survival
#print axioms TupleTransfer.Lower.Collision.sweep_bonus
#print axioms TupleTransfer.Lower.Collision.bonus_survival
#print axioms TupleTransfer.Lower.Collision.pairs_of_margins
#print axioms TupleTransfer.Lower.Collision.twins_of_marginal_mixed
