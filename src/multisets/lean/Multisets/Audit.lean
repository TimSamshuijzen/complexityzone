import Multisets.Tests
import Multisets.FixedInterval
import Multisets.Obstruction
import Multisets.AnalyticResults
import Multisets.FixedInterpolation
import Multisets.FixedSparse
import Multisets.MiddleTests
import Multisets.PeakTests
import Multisets.ProductWindows
import Multisets.MovingTransfer
import Multisets.PrimeIntervals
import Multisets.Parity
import Multisets.Patterns
import Multisets.CellProduct
import Multisets.Weights
import Multisets.Towers
import Multisets.Reciprocals

/-!
# Proof audit

Check the transitive axiom dependencies of public and private declarations.
An unfinished proof depends on `sorryAx`, which is outside the allowed set.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let names : Array Name := env.constants.fold (fun acc n _ =>
    let userName := privateToUserName n
    if (`Multisets).isPrefixOf userName && !userName.isInternal then acc.push n else acc) #[]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  -- Reuse Lean's visited set. The analytic proofs share large subtrees.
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

#print axioms Multisets.first_two_exist
#print axioms Multisets.first_two_sum
#print axioms Multisets.first_double_sum
#print axioms Multisets.first_double_rank
#print axioms Multisets.row_three_sum
#print axioms Multisets.row_three_iff
#print axioms Multisets.row_three_unique
#print axioms Multisets.column_two_count
#print axioms Multisets.infinite_twins_iff
#print axioms Multisets.cell_card
#print axioms Multisets.cell_card_symm
#print axioms Multisets.double_fraction_lower
#print axioms Multisets.double_fraction_tendsto
#print axioms Multisets.largest_pair_iff
#print axioms Multisets.infinite_twins_iff_largest
#print axioms Multisets.gcdCount_eq_hits
#print axioms Multisets.gcdCount_total
#print axioms Multisets.gcdMean_eq
#print axioms Multisets.frequency_eq
#print axioms Multisets.diagonal_symmetry
#print axioms Multisets.diagonal_mean
#print axioms Multisets.infinite_twins_iff_mean
#print axioms Multisets.zeroFraction_finite_limit
#print axioms Multisets.infinite_twins_iff_zeroFraction
#print axioms Multisets.zeroFraction_ratio
#print axioms Multisets.zeroFraction_drop
#print axioms Multisets.zeroFraction_rise
#print axioms Multisets.infinite_twins_iff_drops
#print axioms Multisets.twoColumns_iff
#print axioms Multisets.center_iff
#print axioms Multisets.offCenter_twoColumns
#print axioms Multisets.diagonal_layer
#print axioms Multisets.missTwo_weighted
#print axioms Multisets.missTwo_rate
#print axioms Multisets.missBoth_rate
#print axioms Multisets.conditionalMiss_rate
#print axioms Multisets.secondDistance_eq
#print axioms Multisets.infinite_twins_iff_secondDistance
#print axioms Multisets.exponent_range
#print axioms Multisets.manyTriples
#print axioms Multisets.closeShift_bound
#print axioms Multisets.diagonal_rates
#print axioms Multisets.diagonal_rates_of_fixed
#print axioms Multisets.sparseTwins_of_residues
#print axioms Multisets.conditional_rate_of_estimates
#print axioms Multisets.nearWithoutCenter_spec
#print axioms Multisets.nearWithoutCenter_limit
#print axioms Multisets.progression_mangoldt
#print axioms Multisets.progression_count
#print axioms Multisets.intervalMass_limit
#print axioms Multisets.intervalUniform_growing
#print axioms Multisets.primeScaling
#print axioms Multisets.fixedResidues
#print axioms Multisets.sparseTwins
#print axioms Multisets.zeroFraction_log_limit
#print axioms Multisets.mem_noCenters
#print axioms Multisets.noCenters_limit
#print axioms Multisets.singular_limit
#print axioms Multisets.singular_lower
#print axioms Multisets.productProfile_lower
#print axioms Multisets.PrimeFourier.mainTerm_lower
#print axioms Multisets.PrimeFourier.products_energy_sharp
#print axioms Multisets.PrimeFourier.shifted_products_le_two
#print axioms Multisets.PrimeFourier.movingMass_eq
#print axioms Multisets.PrimeFourier.moving_minor_bound
#print axioms Multisets.PrimeFourier.moving_major_bound
#print axioms Multisets.PrimeFourier.circle_of_arcs
#print axioms Multisets.PrimeFourier.fixedMass_eq
#print axioms Multisets.PrimeFourier.products_energy
#print axioms Multisets.PrimeFourier.fixed_transfer
#print axioms Multisets.PrimeFourier.fixedInterval_of_arcs
#print axioms Multisets.rates_of_density
#print axioms Multisets.rates_of_fixed
#print axioms Multisets.rates_of_fixed_arcs
#print axioms Multisets.rates_of_circle
#print axioms Multisets.obstruction_of_circle
#print axioms Multisets.near_noCenters_limit
#print axioms Multisets.PrimeFourier.fixedCutoff_error
#print axioms Multisets.PrimeFourier.fixedCutoff_energy
#print axioms Multisets.PrimeFourier.fixedArcBounds_iff
#print axioms Multisets.PrimeFourier.primeTest_of_fixedArcBounds
#print axioms Multisets.PrimeFourier.fixedArcBounds_of_primeTest
#print axioms Multisets.PrimeFourier.fixedCutoff_interpolate
#print axioms Multisets.PrimeFourier.best_fixedCutoff
#print axioms Multisets.PrimeFourier.fixedArcBounds_separated
#print axioms Multisets.PrimeFourier.primeTest_concentrated
#print axioms Multisets.PrimeFourier.fixedArcBounds_of_remaining
#print axioms Multisets.PrimeFourier.rates_of_remaining
#print axioms Multisets.PrimeFourier.smoothModel_estimates
#print axioms Multisets.PrimeFourier.primeTest_mixed
#print axioms Multisets.PrimeFourier.primeTest_low_energy
#print axioms Multisets.PrimeFourier.sieved_uniform
#print axioms Multisets.PrimeFourier.rough_discrepancy_small
#print axioms Multisets.PrimeFourier.primeTest_sieved
#print axioms Multisets.PrimeFourier.primeTest_of_real
#print axioms Multisets.PrimeFourier.local_model
#print axioms Multisets.PrimeFourier.primeTest_local
#print axioms Multisets.PrimeFourier.primeTest_small_support
#print axioms Multisets.PrimeFourier.primeTest_interval
#print axioms Multisets.PrimeFourier.remainingTests_iff_middle
#print axioms Multisets.PrimeFourier.rates_of_middle
#print axioms Multisets.PrimeFourier.singularSum_error
#print axioms Multisets.PrimeFourier.shiftAverage_bound
#print axioms Multisets.PrimeFourier.densityAverage_error
#print axioms Multisets.PrimeFourier.ramanujan_error
#print axioms Multisets.PrimeFourier.ramanujan_growing
#print axioms Multisets.PrimeFourier.ramanujan_log
#print axioms Multisets.PrimeFourier.periodic_difference
#print axioms Multisets.PrimeFourier.ramanujan_leakage
#print axioms Multisets.PrimeFourier.leakage_small
#print axioms Multisets.PrimeFourier.primeTest_of_rational_arcs
#print axioms Multisets.PrimeFourier.middleTests_of_rational_arcs
#print axioms Multisets.PrimeFourier.smooth_off_peak
#print axioms Multisets.PrimeFourier.primeTest_peaks
#print axioms Multisets.PrimeFourier.rational_integral_bound
#print axioms Multisets.PrimeFourier.product_window_bound
#print axioms Multisets.PrimeFourier.middleTests_of_windows
#print axioms Multisets.Tests.row_nine_distance_two
#print axioms Multisets.InCell.unique
#print axioms Multisets.exists_cell
#print axioms Multisets.cell_eq_image
#print axioms Multisets.smooth_card
#print axioms Multisets.cell_disjoint
#print axioms Multisets.InCell.mul
#print axioms Multisets.InCell.of_dvd
#print axioms Multisets.InCell.gcd_lcm
#print axioms Multisets.inCell_iff_rows
#print axioms Multisets.inCell_iff_ofRows
#print axioms Multisets.rows_mul
#print axioms Multisets.odd_eq_image_shift
#print axioms Multisets.card_odd
#print axioms Multisets.card_filter_dvd
#print axioms Multisets.card_filter_dvd_mul
#print axioms Multisets.squarefree_card
#print axioms Multisets.squarefree_diagonal
#print axioms Multisets.sum_moebius_cell
#print axioms Multisets.sum_moebius_row
#print axioms Multisets.antidiagonal_card
#print axioms Multisets.column_card_sum
#print axioms Multisets.row_card_sum
#print axioms Multisets.rectangle_card
#print axioms Multisets.knight_card
#print axioms Multisets.diagonal_card
#print axioms Multisets.diagonal_card_sub
#print axioms Multisets.prod_cell
#print axioms Multisets.prod_cell_pow
#print axioms Multisets.sum_cell_pascal
#print axioms Multisets.columnSeries_mul_prod
#print axioms Multisets.sum_cell_two
#print axioms Multisets.tower_card_sum
#print axioms Multisets.tower_card_tail
#print axioms Multisets.tower_card_two
#print axioms Multisets.tower_eq_cell_iff
#print axioms Multisets.tower_eq_empty_iff
#print axioms Multisets.tower_card_total
#print axioms Multisets.hasSum_row_succ
#print axioms Multisets.hasSum_row_two
