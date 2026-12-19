import BitstringSieve.DepthTransfer
import BitstringSieve.ShortWindows
import BitstringSieve.Quadratic
import BitstringSieve.MixedSlope
import BitstringSieve.MixedLoss
import BitstringSieve.MixedKernel
import BitstringSieve.MixedCancellation
import BitstringSieve.MixedComplement
import BitstringSieve.MixedTwoBlock
import BitstringSieve.MixedDeterminant
import BitstringSieve.MixedShortShifts
import BitstringSieve.MixedAccumulation
import BitstringSieve.MixedEqualConductor
import BitstringSieve.MixedJacobiPhases
import BitstringSieve.MixedAlignment
import BitstringSieve.MixedSharedPrime
import BitstringSieve.MixedPrimeSteps
import BitstringSieve.MixedFixedPower
import BitstringSieve.MixedBinaryTernary
import BitstringSieve.MixedSingleTwist
import BitstringSieve.MixedShortLines
import BitstringSieve.MixedDistinguishedPrimes
import BitstringSieve.MixedLiftVariance
import BitstringSieve.MixedLocalDensities
import BitstringSieve.MixedSelectedFrequencies
import BitstringSieve.MixedKloostermanBoxes
import BitstringSieve.MixedPrimeSquares
import BitstringSieve.MixedColumnRatios
import BitstringSieve.MixedDistinctRectangles
import BitstringSieve.MixedReciprocalSections
import BitstringSieve.MixedGapAverages
import BitstringSieve.MixedQuarticFibres
import BitstringSieve.MixedLevelTranslates
import BitstringSieve.MixedQuarticMonodromy
import BitstringSieve.MixedRectangleOverlaps
import BitstringSieve.MixedProductMatrices
import BitstringSieve.MixedScalarRatios
import BitstringSieve.MixedGapCharacterMoment
import BitstringSieve.MixedFixedTriangles
import BitstringSieve.MixedSharedCells
import BitstringSieve.MixedLargeDeterminants
import BitstringSieve.MixedConstantDirection
import BitstringSieve.MixedEvenRatios
import BitstringSieve.MixedDenominatorTwists
import BitstringSieve.MixedCubicLines
import BitstringSieve.MixedCommonHeights
import BitstringSieve.MixedMobiusSquares
import BitstringSieve.MixedPhaseZero
import BitstringSieve.MixedPrimeCosets
import BitstringSieve.MixedPartialTriples
import BitstringSieve.MixedDirectionCycles
import BitstringSieve.MixedDirectionLags
import BitstringSieve.MixedLargeHeight
import BitstringSieve.MixedAnchorTails
import BitstringSieve.MixedCrossingCells
import BitstringSieve.MixedPrivateRow
import BitstringSieve.MixedRowEnergyTail
import BitstringSieve.MixedTwoRootTail
import BitstringSieve.MixedAlignedEdges
import BitstringSieve.MixedAnchorPin
import BitstringSieve.MixedSlopeSquares
import BitstringSieve.MixedCubicRotations
import BitstringSieve.MixedNumeratorSums
import BitstringSieve.MixedFourfoldRelations
import BitstringSieve.MixedOrbitNorms
import BitstringSieve.EvenPairs
import BitstringSieve.ThreeOrMore
import BitstringSieve.HybridSigns
import BitstringSieve.CompositeTuples
import BitstringSieve.PatternMasks
import BitstringSieve.ProperProducts
import BitstringSieve.CentralDivisors
import BitstringSieve.RoughInverse
import BitstringSieve.QuarterFactors
import BitstringSieve.DominantDivisor
import BitstringSieve.ThreePrimeRegion
import BitstringSieve.OrderedCorrection
import BitstringSieve.GroupedFactors
import BitstringSieve.DivisorObstruction
import BitstringSieve.RoughBlocks
import BitstringSieve.PositivePairs
import BitstringSieve.ProfileBias
import BitstringSieve.TwoLargeCounts
import BitstringSieve.LowPositive
import BitstringSieve.RoughSigns
import BitstringSieve.OvertoneLedger
import BitstringSieve.SwitchedSemiprimes
import BitstringSieve.AbsentDivisors
import BitstringSieve.WideDivisors
import BitstringSieve.HitSplits
import BitstringSieve.JointSieve
import BitstringSieve.OrderedTrials
import BitstringSieve.CompanionCounts
import BitstringSieve.EmptyGroups
import BitstringSieve.AdjacentRecovery
import BitstringSieve.CofactorSieve
import BitstringSieve.ParitySieve
import BitstringSieve.BandCorrelation
import BitstringSieve.FactorContrast
import BitstringSieve.NoBandHit
import BitstringSieve.SingleHit
import BitstringSieve.ForcedPrime
import BitstringSieve.GaussPair
import BitstringSieve.JointSpectrum
import BitstringSieve.RelativePhase
import BitstringSieve.CrossModuli
import BitstringSieve.PrincipalMultiples
import BitstringSieve.ThreePairings
import BitstringSieve.AnchoredCompletions
import BitstringSieve.ShortDeterminants
import BitstringSieve.CongruenceErrors
import BitstringSieve.ThreePrimeIndices
import BitstringSieve.JointFactors
import BitstringSieve.DualWindows
import BitstringSieve.ConductorBands
import BitstringSieve.PhasePairing
import BitstringSieve.DirichletBounds
import BitstringSieve.NeighborCorrelations
import BitstringSieve.RoughChanges
import BitstringSieve.JointCounts
import BitstringSieve.MobiusTail
import BitstringSieve.ActivePairs
import BitstringSieve.AdaptiveBudget
import BitstringSieve.OverlappingProducts
import BitstringSieve.SameParity
import BitstringSieve.OddNeighbors
import BitstringSieve.OddPhases
import BitstringSieve.CorrelationFlow
import BitstringSieve.InverseProjection
import BitstringSieve.LargestPrime
import BitstringSieve.SimultaneousFactors
import BitstringSieve.FifthRoot
import BitstringSieve.SemiprimePairing
import BitstringSieve.CofactorOverlap
import BitstringSieve.PrimeTriple
import BitstringSieve.LargeDivisor
import BitstringSieve.BalancedTransfer
import BitstringSieve.ShortPairs
import BitstringSieve.LongCofactor
import BitstringSieve.LeastQuotient

/-!
# Audit: no `sorry`, no extra axioms, and the open statements are definitions

This file proves nothing.  When it is compiled it inspects every declaration of the project
and stops the build with an error unless all of the following hold.

* No declaration contains a `sorry`, and no theorem depends on one.
* The project uses no axioms other than Lean's three standard ones (`propext`,
  `Classical.choice`, `Quot.sound`).  In particular there is no `native_decide`.
* The statements that the paper needs and that nobody can prove (the hypotheses about the
  window, and the conjecture itself) are *definitions*, not theorems.

It then prints the numbers.

"No `sorry`" does not mean that the conjecture is proved.  Until 4 December 2026 the missing
step was a theorem with a `sorry`; it is a hypothesis now (`Main.lean`), and every theorem
about prime tuples has it, or a stronger one, as an assumption.
-/

open Lean Elab Command

namespace SieveAudit

def isProject (n : Name) : Bool := (`BitstringSieve).isPrefixOf n

def valueOf (ci : ConstantInfo) : Option Expr :=
  match ci with
  | .defnInfo v => some v.value
  | .thmInfo v => some v.value
  | .opaqueInfo v => some v.value
  | _ => none

def usedConstants (ci : ConstantInfo) : Array Name :=
  match valueOf ci with
  | some v => ci.type.getUsedConstants ++ v.getUsedConstants
  | none => ci.type.getUsedConstants

/-- Does the declaration contain a `sorry` itself? -/
def containsSorry (env : Environment) (n : Name) : Bool :=
  match env.find? n with
  | some ci => (usedConstants ci).contains ``sorryAx
  | none => false

/-- Does the declaration depend on a `sorry`, directly or through other declarations of the
project?  (Mathlib contains no `sorry`, so only project declarations need to be followed.) -/
partial def reachesSorry (env : Environment) (n : Name) :
    StateM (Std.HashMap Name Bool) Bool := do
  if n == ``sorryAx then return true
  if !isProject n then return false
  if let some b := (← get)[n]? then return b
  modify fun m => m.insert n false
  let some ci := env.find? n | return false
  let mut res := false
  for c in usedConstants ci do
    if ← reachesSorry env c then res := true
  modify fun m => m.insert n res
  return res

structure AxState where
  visited : NameSet := {}
  axioms : Array Name := #[]

/-- Collect every axiom that the declaration depends on (through Mathlib as well). -/
partial def collectAx (env : Environment) (c : Name) : StateM AxState Unit := do
  if (← get).visited.contains c then return
  modify fun s => { s with visited := s.visited.insert c }
  let collectExpr (e : Expr) : StateM AxState Unit := e.getUsedConstants.forM (collectAx env)
  match env.find? c with
  | some (.axiomInfo _) => modify fun s => { s with axioms := s.axioms.push c }
  | some (.defnInfo v) => collectExpr v.type *> collectExpr v.value
  | some (.thmInfo v) => collectExpr v.type *> collectExpr v.value
  | some (.opaqueInfo v) => collectExpr v.type *> collectExpr v.value
  | some (.quotInfo _) => pure ()
  | some (.ctorInfo v) => collectExpr v.type
  | some (.recInfo v) => collectExpr v.type
  | some (.inductInfo v) => collectExpr v.type *> v.ctors.forM (collectAx env)
  | none => pure ()

end SieveAudit

open SieveAudit in
run_cmd do
  let env ← getEnv
  let names : Array Name :=
    env.constants.fold (fun acc n _ => if isProject n then acc.push n else acc) #[]
  let isThm (n : Name) : Bool :=
    !n.isInternal && (match env.find? n with | some (.thmInfo _) => true | _ => false)
  let thms := names.filter isThm
  -- 1. the declarations that contain a `sorry`
  let direct := (names.filter (containsSorry env)).qsort Name.lt
  let expectedDirect : Array Name := #[]
  unless direct == expectedDirect do
    throwError "unexpected set of declarations with a sorry: {direct}"
  -- 2. the theorems that depend on a `sorry`
  let (flags, _) := Id.run ((thms.mapM (reachesSorry env)).run {})
  let dependent := (((thms.zip flags).filter (·.2)).map (·.1)).qsort Name.lt
  let expectedDependent : Array Name := #[]
  unless dependent == expectedDependent do
    throwError "unexpected set of theorems that depend on a sorry: {dependent}"
  -- 3. the axioms (starting from the declarations written in the source files; names that
  --    the compiler generates for executable code are not part of any proof)
  let roots := names.filter fun n => !n.isInternal
  let (_, st) := Id.run ((roots.forM (collectAx env)).run {})
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let bad := st.axioms.filter fun a => !allowed.contains a
  unless bad.isEmpty do
    throwError "unexpected axioms: {bad}"
  -- 4. the open statements are definitions, not theorems
  let hypotheses : Array Name := #[
    `BitstringSieve.StatisticallyRepresentative,
    `BitstringSieve.WindowRatio,
    `BitstringSieve.AverageWindowRatio,
    `BitstringSieve.WindowLowerBound,
    `BitstringSieve.WindowSupply,
    `BitstringSieve.HardyLittlewood,
    `BitstringSieve.InfinitelyManyPrimeTuples]
  for h in hypotheses do
    match env.find? h with
    | some (.defnInfo _) => pure ()
    | _ => throwError "{h} is expected to be a definition"
  logInfo m!"AUDIT: {thms.size} theorems; {thms.size - dependent.size} proved without sorry; \
    {direct.size} contain a sorry; {dependent.size - direct.size} more depend on a sorry. \
    {hypotheses.size} open statements are definitions, not theorems: {hypotheses}. \
    Axioms used by the whole project: {st.axioms.qsort Name.lt}"

#print axioms BitstringSieve.sieve_correct
#print axioms BitstringSieve.candidateCount_primorial
#print axioms BitstringSieve.twin_constant_limit
#print axioms BitstringSieve.expectedCount_tendsto_atTop
#print axioms BitstringSieve.rowElims_ratio_tendsto
#print axioms BitstringSieve.longWindow_ratio_tendsto
#print axioms BitstringSieve.intervalCount_before_next_prime
#print axioms BitstringSieve.windowSupply_iff
#print axioms BitstringSieve.infinitelyMany_of_averageWindowRatio
#print axioms BitstringSieve.infinitelyMany_of_hardyLittlewood
#print axioms BitstringSieve.Depth.class_estimate
#print axioms BitstringSieve.early_interval_ratio
#print axioms BitstringSieve.window_upper
#print axioms BitstringSieve.lateRatio_log_bound
#print axioms BitstringSieve.lateRatio_tendsto_zero
#print axioms BitstringSieve.stageRatio_iff_averageWindowRatio
#print axioms BitstringSieve.infinitelyMany_of_stageRatio
#print axioms BitstringSieve.depth_transfer
#print axioms BitstringSieve.Depth.boundary_log_bound
#print axioms BitstringSieve.stageRatio_sub_tendsto_zero
#print axioms BitstringSieve.Quad.sift_upper
#print axioms BitstringSieve.Quad.badPairs_card
#print axioms BitstringSieve.Quad.level_of_grid
#print axioms BitstringSieve.Quad.doubles_bound
#print axioms BitstringSieve.Quad.moving_bound
#print axioms BitstringSieve.Quad.quadratic_bound
#print axioms BitstringSieve.Mixed.increment_bound
#print axioms BitstringSieve.Mixed.linear_bound
#print axioms BitstringSieve.Mixed.mixed_identity
#print axioms BitstringSieve.Mixed.tailSum_composite
#print axioms BitstringSieve.Mixed.power_negligible
#print axioms BitstringSieve.Mixed.slope_iff_tail
#print axioms BitstringSieve.Mixed.lost_bounds
#print axioms BitstringSieve.Mixed.lost_remainder
#print axioms BitstringSieve.Mixed.Model.blend_orthogonal
#print axioms BitstringSieve.Mixed.Model.blend_square
#print axioms BitstringSieve.Mixed.Model.hit_square
#print axioms BitstringSieve.Mixed.small_factor_bound
#print axioms BitstringSieve.Mixed.tail_plus_rough
#print axioms BitstringSieve.Mixed.Complement.odd_zero
#print axioms BitstringSieve.Mixed.Complement.four
#print axioms BitstringSieve.Mixed.Complement.dominant
#print axioms BitstringSieve.Mixed.Complement.total_identity
#print axioms BitstringSieve.Mixed.Complement.prime_iff_even
#print axioms BitstringSieve.Mixed.TwoBlock.test_iff
#print axioms BitstringSieve.Mixed.TwoBlock.split
#print axioms BitstringSieve.Mixed.TwoBlock.identity
#print axioms BitstringSieve.Mixed.TwoBlock.limit_iff
#print axioms BitstringSieve.Mixed.Determinant.line_iff
#print axioms BitstringSieve.Mixed.Determinant.product_score
#print axioms BitstringSieve.Mixed.Determinant.local_factor
#print axioms BitstringSieve.Mixed.Determinant.center_limit
#print axioms BitstringSieve.Mixed.Determinant.exceptional_count
#print axioms BitstringSieve.Mixed.ShortShifts.exchange
#print axioms BitstringSieve.Mixed.ShortShifts.transfer
#print axioms BitstringSieve.Mixed.ShortShifts.decompose
#print axioms BitstringSieve.Mixed.ShortShifts.differences
#print axioms BitstringSieve.Mixed.ShortShifts.limit_iff
#print axioms BitstringSieve.Mixed.ShortShifts.cov_sub_cov
#print axioms BitstringSieve.Mixed.ShortShifts.prime_step
#print axioms BitstringSieve.Mixed.Accumulation.endpoint_bound
#print axioms BitstringSieve.Mixed.Accumulation.sum_model
#print axioms BitstringSieve.Mixed.Accumulation.terminal
#print axioms BitstringSieve.Mixed.Accumulation.tail_iff
#print axioms BitstringSieve.Mixed.Accumulation.grouped_error
#print axioms BitstringSieve.Mixed.Accumulation.character_block
#print axioms BitstringSieve.Mixed.EqualConductor.mass
#print axioms BitstringSieve.Mixed.EqualConductor.dilation
#print axioms BitstringSieve.Mixed.EqualConductor.equal_formula
#print axioms BitstringSieve.Mixed.EqualConductor.inverse_formula
#print axioms BitstringSieve.Mixed.EqualConductor.match_weights
#print axioms BitstringSieve.Mixed.EqualConductor.product_match
#print axioms BitstringSieve.Mixed.EqualConductor.off_bound
#print axioms BitstringSieve.Mixed.EqualConductor.comparison_iff
#print axioms BitstringSieve.Mixed.JacobiPhases.shifted_jacobi
#print axioms BitstringSieve.Mixed.JacobiPhases.shift_unit
#print axioms BitstringSieve.Mixed.JacobiPhases.inverse_shifted
#print axioms BitstringSieve.Mixed.JacobiPhases.shifted_gauss
#print axioms BitstringSieve.Mixed.JacobiPhases.phase_unit
#print axioms BitstringSieve.Mixed.JacobiPhases.inverse_match
#print axioms BitstringSieve.Mixed.JacobiPhases.shifted_square
#print axioms BitstringSieve.Mixed.JacobiPhases.square_recover
#print axioms BitstringSieve.Mixed.JacobiPhases.isolate_first
#print axioms BitstringSieve.Mixed.JacobiPhases.split_groups
#print axioms BitstringSieve.Mixed.Alignment.factor_row
#print axioms BitstringSieve.Mixed.Alignment.cofactor_progression
#print axioms BitstringSieve.Mixed.Alignment.rough_split
#print axioms BitstringSieve.Mixed.Alignment.count_table
#print axioms BitstringSieve.Mixed.Alignment.model_margins
#print axioms BitstringSieve.Mixed.Alignment.row_smoothing
#print axioms BitstringSieve.Mixed.Alignment.signed_rows
#print axioms BitstringSieve.Mixed.Alignment.mass_bound
#print axioms BitstringSieve.Mixed.Alignment.distinct_pairs
#print axioms BitstringSieve.Mixed.Alignment.diagonal_bound
#print axioms BitstringSieve.Mixed.Alignment.variance_bound
#print axioms BitstringSieve.Mixed.Alignment.limit_iff
#print axioms BitstringSieve.Mixed.SharedPrime.forms
#print axioms BitstringSieve.Mixed.SharedPrime.forbidden_card
#print axioms BitstringSieve.Mixed.SharedPrime.units
#print axioms BitstringSieve.Mixed.SharedPrime.residue_factor
#print axioms BitstringSieve.Mixed.SharedPrime.triangular
#print axioms BitstringSieve.Mixed.SharedPrime.energy_factor
#print axioms BitstringSieve.Mixed.SharedPrime.pair_square
#print axioms BitstringSieve.Mixed.SharedPrime.center_sum
#print axioms BitstringSieve.Mixed.SharedPrime.sparse
#print axioms BitstringSieve.Mixed.SharedPrime.variance_iff
#print axioms BitstringSieve.Mixed.PrimeSteps.six
#print axioms BitstringSieve.Mixed.PrimeSteps.centered_lag
#print axioms BitstringSieve.Mixed.PrimeSteps.wave
#print axioms BitstringSieve.Mixed.PrimeSteps.orthogonal
#print axioms BitstringSieve.Mixed.PrimeSteps.project
#print axioms BitstringSieve.Mixed.PrimeSteps.refine_row
#print axioms BitstringSieve.Mixed.PrimeSteps.five_lower
#print axioms BitstringSieve.Mixed.PrimeSteps.subtract_model
#print axioms BitstringSieve.Mixed.PrimeSteps.increment
#print axioms BitstringSieve.Mixed.PrimeSteps.geometric
#print axioms BitstringSieve.Mixed.PrimeSteps.weighted_lower
#print axioms BitstringSieve.Mixed.PrimeSteps.one_sided
#print axioms BitstringSieve.Mixed.FixedPower.off_diagonal
#print axioms BitstringSieve.Mixed.FixedPower.contrast_sum
#print axioms BitstringSieve.Mixed.FixedPower.gram_digit
#print axioms BitstringSieve.Mixed.FixedPower.outside
#print axioms BitstringSieve.Mixed.FixedPower.legal_digit
#print axioms BitstringSieve.Mixed.FixedPower.gram_energy
#print axioms BitstringSieve.Mixed.FixedPower.expand_digits
#print axioms BitstringSieve.Mixed.FixedPower.self_pair
#print axioms BitstringSieve.Mixed.FixedPower.sandwich
#print axioms BitstringSieve.Mixed.FixedPower.binary_error
#print axioms BitstringSieve.Mixed.FixedPower.binary_split
#print axioms BitstringSieve.Mixed.FixedPower.binary_signed
#print axioms BitstringSieve.Mixed.FixedPower.corrected_coefficient
#print axioms BitstringSieve.Mixed.FixedPower.corrected_single
#print axioms BitstringSieve.Mixed.FixedPower.corrected_lower
#print axioms BitstringSieve.Mixed.FixedPower.hidden_bias
#print axioms BitstringSieve.Mixed.FixedPower.squeeze
#print axioms BitstringSieve.Mixed.BinaryTernary.spread_nonneg
#print axioms BitstringSieve.Mixed.BinaryTernary.spread_zero
#print axioms BitstringSieve.Mixed.BinaryTernary.spread_energy
#print axioms BitstringSieve.Mixed.BinaryTernary.six_cells
#print axioms BitstringSieve.Mixed.BinaryTernary.three_parts
#print axioms BitstringSieve.Mixed.BinaryTernary.hidden
#print axioms BitstringSieve.Mixed.BinaryTernary.add_margins
#print axioms BitstringSieve.Mixed.BinaryTernary.complement
#print axioms BitstringSieve.Mixed.BinaryTernary.both_composite
#print axioms BitstringSieve.Mixed.BinaryTernary.depth_grid
#print axioms BitstringSieve.Mixed.BinaryTernary.depth_bound
#print axioms BitstringSieve.Mixed.BinaryTernary.diagonal
#print axioms BitstringSieve.Mixed.BinaryTernary.bulk
#print axioms BitstringSieve.Mixed.BinaryTernary.quadratic
#print axioms BitstringSieve.Mixed.BinaryTernary.log_ratio
#print axioms BitstringSieve.Mixed.BinaryTernary.curvature
#print axioms BitstringSieve.Mixed.SingleTwist.eight
#print axioms BitstringSieve.Mixed.SingleTwist.flip
#print axioms BitstringSieve.Mixed.SingleTwist.table
#print axioms BitstringSieve.Mixed.SingleTwist.twenty_seven
#print axioms BitstringSieve.Mixed.SingleTwist.cubic
#print axioms BitstringSieve.Mixed.SingleTwist.five
#print axioms BitstringSieve.Mixed.SingleTwist.six_terms
#print axioms BitstringSieve.Mixed.SingleTwist.six_bound
#print axioms BitstringSieve.Mixed.SingleTwist.half_period
#print axioms BitstringSieve.Mixed.SingleTwist.large_factors
#print axioms BitstringSieve.Mixed.SingleTwist.replace_one
#print axioms BitstringSieve.Mixed.SingleTwist.replace_both
#print axioms BitstringSieve.Mixed.SingleTwist.vaughan
#print axioms BitstringSieve.Mixed.SingleTwist.local_five
#print axioms BitstringSieve.Mixed.SingleTwist.compare_model
#print axioms BitstringSieve.Mixed.SingleTwist.quadratic_step
#print axioms BitstringSieve.Mixed.ShortLines.full_coefficient
#print axioms BitstringSieve.Mixed.ShortLines.small_coefficient
#print axioms BitstringSieve.Mixed.ShortLines.all_divisors
#print axioms BitstringSieve.Mixed.ShortLines.large_divisors
#print axioms BitstringSieve.Mixed.ShortLines.packet_sum
#print axioms BitstringSieve.Mixed.ShortLines.edge
#print axioms BitstringSieve.Mixed.ShortLines.unique_solution
#print axioms BitstringSieve.Mixed.ShortLines.short_product
#print axioms BitstringSieve.Mixed.ShortLines.mode
#print axioms BitstringSieve.Mixed.ShortLines.frequency_support
#print axioms BitstringSieve.Mixed.ShortLines.collision
#print axioms BitstringSieve.Mixed.ShortLines.balanced
#print axioms BitstringSieve.Mixed.ShortLines.unbalanced
#print axioms BitstringSieve.Mixed.ShortLines.one_large_prime
#print axioms BitstringSieve.Mixed.ShortLines.comparable
#print axioms BitstringSieve.Mixed.DistinguishedPrimes.progression
#print axioms BitstringSieve.Mixed.DistinguishedPrimes.clear_denominators
#print axioms BitstringSieve.Mixed.DistinguishedPrimes.average_collisions
#print axioms BitstringSieve.Mixed.DistinguishedPrimes.moment
#print axioms BitstringSieve.Mixed.DistinguishedPrimes.multiplicity
#print axioms BitstringSieve.Mixed.DistinguishedPrimes.long_factor
#print axioms BitstringSieve.Mixed.DistinguishedPrimes.normalize
#print axioms BitstringSieve.Mixed.DistinguishedPrimes.comparable
#print axioms BitstringSieve.Mixed.DistinguishedPrimes.fourth
#print axioms BitstringSieve.Mixed.DistinguishedPrimes.sixth
#print axioms BitstringSieve.Mixed.DistinguishedPrimes.type_one
#print axioms BitstringSieve.Mixed.DistinguishedPrimes.centered
#print axioms BitstringSieve.Mixed.LiftVariance.fiber
#print axioms BitstringSieve.Mixed.LiftVariance.remove_zero
#print axioms BitstringSieve.Mixed.LiftVariance.good_divisors
#print axioms BitstringSieve.Mixed.LiftVariance.switch_divisor
#print axioms BitstringSieve.Mixed.LiftVariance.switch_error
#print axioms BitstringSieve.Mixed.LiftVariance.progression_nonzero
#print axioms BitstringSieve.Mixed.LiftVariance.common_prime
#print axioms BitstringSieve.Mixed.LiftVariance.fourth_box
#print axioms BitstringSieve.Mixed.LiftVariance.sixth_box
#print axioms BitstringSieve.Mixed.LiftVariance.loss_budget
#print axioms BitstringSieve.Mixed.LiftVariance.regroup
#print axioms BitstringSieve.Mixed.LiftVariance.comparable_fourth
#print axioms BitstringSieve.Mixed.LiftVariance.comparable_edge
#print axioms BitstringSieve.Mixed.LiftVariance.uniform_edge
#print axioms BitstringSieve.Mixed.LocalDensities.append_fraction
#print axioms BitstringSieve.Mixed.LocalDensities.shared
#print axioms BitstringSieve.Mixed.LocalDensities.common_divisor
#print axioms BitstringSieve.Mixed.LocalDensities.spacing
#print axioms BitstringSieve.Mixed.LocalDensities.forced
#print axioms BitstringSieve.Mixed.LocalDensities.normalize
#print axioms BitstringSieve.Mixed.LocalDensities.crt_nonzero
#print axioms BitstringSieve.Mixed.LocalDensities.shifted_product
#print axioms BitstringSieve.Mixed.LocalDensities.local_sizes
#print axioms BitstringSieve.Mixed.LocalDensities.local_sum
#print axioms BitstringSieve.Mixed.LocalDensities.inverse_scale
#print axioms BitstringSieve.Mixed.LocalDensities.regroup
#print axioms BitstringSieve.Mixed.LocalDensities.comparable
#print axioms BitstringSieve.Mixed.LocalDensities.overlap
#print axioms BitstringSieve.Mixed.LocalDensities.short_sixth
#print axioms BitstringSieve.Mixed.LocalDensities.short_box
#print axioms BitstringSieve.Mixed.LocalDensities.uniform_free
#print axioms BitstringSieve.Mixed.LocalDensities.uniform_fourth
#print axioms BitstringSieve.Mixed.LocalDensities.uniform_sixth
#print axioms BitstringSieve.Mixed.LocalDensities.limits
#print axioms BitstringSieve.Mixed.SelectedFrequencies.inverse_lifts
#print axioms BitstringSieve.Mixed.SelectedFrequencies.phase
#print axioms BitstringSieve.Mixed.SelectedFrequencies.restrict_inverse
#print axioms BitstringSieve.Mixed.SelectedFrequencies.difference
#print axioms BitstringSieve.Mixed.SelectedFrequencies.cross_bound
#print axioms BitstringSieve.Mixed.SelectedFrequencies.factor_count
#print axioms BitstringSieve.Mixed.SelectedFrequencies.expand
#print axioms BitstringSieve.Mixed.SelectedFrequencies.pair_bound
#print axioms BitstringSieve.Mixed.SelectedFrequencies.normalize
#print axioms BitstringSieve.Mixed.SelectedFrequencies.old_transition
#print axioms BitstringSieve.Mixed.SelectedFrequencies.selected
#print axioms BitstringSieve.Mixed.SelectedFrequencies.centered_fourth
#print axioms BitstringSieve.Mixed.SelectedFrequencies.overlap
#print axioms BitstringSieve.Mixed.SelectedFrequencies.fifth_cut
#print axioms BitstringSieve.Mixed.SelectedFrequencies.third_cut
#print axioms BitstringSieve.Mixed.SelectedFrequencies.uniform
#print axioms BitstringSieve.Mixed.SelectedFrequencies.remaining_interval
#print axioms BitstringSieve.Mixed.SelectedFrequencies.separate_low
#print axioms BitstringSieve.Mixed.SelectedFrequencies.separate_high
#print axioms BitstringSieve.Mixed.SelectedFrequencies.cutoff
#print axioms BitstringSieve.Mixed.SelectedFrequencies.regroup
#print axioms BitstringSieve.Mixed.SelectedFrequencies.boundary
#print axioms BitstringSieve.Mixed.KloostermanBoxes.gram
#print axioms BitstringSieve.Mixed.KloostermanBoxes.rectangle
#print axioms BitstringSieve.Mixed.KloostermanBoxes.corners
#print axioms BitstringSieve.Mixed.KloostermanBoxes.determinant
#print axioms BitstringSieve.Mixed.KloostermanBoxes.local_left
#print axioms BitstringSieve.Mixed.KloostermanBoxes.local_right
#print axioms BitstringSieve.Mixed.KloostermanBoxes.exceptional_line
#print axioms BitstringSieve.Mixed.KloostermanBoxes.square_part
#print axioms BitstringSieve.Mixed.KloostermanBoxes.dimensions
#print axioms BitstringSieve.Mixed.KloostermanBoxes.strata
#print axioms BitstringSieve.Mixed.KloostermanBoxes.shared_divisor
#print axioms BitstringSieve.Mixed.KloostermanBoxes.mean_gcd
#print axioms BitstringSieve.Mixed.KloostermanBoxes.density
#print axioms BitstringSieve.Mixed.KloostermanBoxes.budget
#print axioms BitstringSieve.Mixed.KloostermanBoxes.row
#print axioms BitstringSieve.Mixed.KloostermanBoxes.separate
#print axioms BitstringSieve.Mixed.KloostermanBoxes.separate_cut
#print axioms BitstringSieve.Mixed.KloostermanBoxes.separate_long
#print axioms BitstringSieve.Mixed.KloostermanBoxes.limits
#print axioms BitstringSieve.Mixed.PrimeSquares.square_zero
#print axioms BitstringSieve.Mixed.PrimeSquares.inverse_lift
#print axioms BitstringSieve.Mixed.PrimeSquares.phase_lift
#print axioms BitstringSieve.Mixed.PrimeSquares.phase_at_root
#print axioms BitstringSieve.Mixed.PrimeSquares.root_lift
#print axioms BitstringSieve.Mixed.PrimeSquares.total_lift
#print axioms BitstringSieve.Mixed.PrimeSquares.one_lift
#print axioms BitstringSieve.Mixed.PrimeSquares.lift_sum
#print axioms BitstringSieve.Mixed.PrimeSquares.lift_cases
#print axioms BitstringSieve.Mixed.PrimeSquares.distinct_roots
#print axioms BitstringSieve.Mixed.PrimeSquares.eliminate
#print axioms BitstringSieve.Mixed.PrimeSquares.critical_value
#print axioms BitstringSieve.Mixed.PrimeSquares.digit_balance
#print axioms BitstringSieve.Mixed.PrimeSquares.row_balance
#print axioms BitstringSieve.Mixed.PrimeSquares.alternating
#print axioms BitstringSieve.Mixed.PrimeSquares.forced_rows
#print axioms BitstringSieve.Mixed.PrimeSquares.square_strata
#print axioms BitstringSieve.Mixed.PrimeSquares.class_cauchy
#print axioms BitstringSieve.Mixed.PrimeSquares.local_cost
#print axioms BitstringSieve.Mixed.PrimeSquares.exceptional_cost
#print axioms BitstringSieve.Mixed.PrimeSquares.outside_cost
#print axioms BitstringSieve.Mixed.PrimeSquares.loss_mono
#print axioms BitstringSieve.Mixed.PrimeSquares.row_endpoint
#print axioms BitstringSieve.Mixed.PrimeSquares.uniform
#print axioms BitstringSieve.Mixed.PrimeSquares.comparable
#print axioms BitstringSieve.Mixed.PrimeSquares.separate_endpoint
#print axioms BitstringSieve.Mixed.PrimeSquares.separate
#print axioms BitstringSieve.Mixed.PrimeSquares.separate_free
#print axioms BitstringSieve.Mixed.PrimeSquares.separate_long
#print axioms BitstringSieve.Mixed.ColumnRatios.dual_fourth
#print axioms BitstringSieve.Mixed.ColumnRatios.shared_columns
#print axioms BitstringSieve.Mixed.ColumnRatios.ratio_weights
#print axioms BitstringSieve.Mixed.ColumnRatios.lattice_det
#print axioms BitstringSieve.Mixed.ColumnRatios.difference
#print axioms BitstringSieve.Mixed.ColumnRatios.level_count
#print axioms BitstringSieve.Mixed.ColumnRatios.radial
#print axioms BitstringSieve.Mixed.ColumnRatios.singular
#print axioms BitstringSieve.Mixed.ColumnRatios.stationary
#print axioms BitstringSieve.Mixed.ColumnRatios.singleton_ratio
#print axioms BitstringSieve.Mixed.ColumnRatios.singleton_free
#print axioms BitstringSieve.Mixed.ColumnRatios.affine_pairs
#print axioms BitstringSieve.Mixed.ColumnRatios.dimensions
#print axioms BitstringSieve.Mixed.ColumnRatios.local_costs
#print axioms BitstringSieve.Mixed.ColumnRatios.ratio_budget
#print axioms BitstringSieve.Mixed.ColumnRatios.large_bad
#print axioms BitstringSieve.Mixed.ColumnRatios.rank_support
#print axioms BitstringSieve.Mixed.ColumnRatios.critical_scale
#print axioms BitstringSieve.Mixed.ColumnRatios.repeated_row
#print axioms BitstringSieve.Mixed.ColumnRatios.repeated_union
#print axioms BitstringSieve.Mixed.ColumnRatios.row_center
#print axioms BitstringSieve.Mixed.ColumnRatios.row_dimensions
#print axioms BitstringSieve.Mixed.ColumnRatios.thinning
#print axioms BitstringSieve.Mixed.DistinctRectangles.remove_repeats
#print axioms BitstringSieve.Mixed.DistinctRectangles.unique_corner
#print axioms BitstringSieve.Mixed.DistinctRectangles.match_rows
#print axioms BitstringSieve.Mixed.DistinctRectangles.affine_match
#print axioms BitstringSieve.Mixed.DistinctRectangles.slice_dimension
#print axioms BitstringSieve.Mixed.DistinctRectangles.proportional_minor
#print axioms BitstringSieve.Mixed.DistinctRectangles.small_minor
#print axioms BitstringSieve.Mixed.DistinctRectangles.slope_gap
#print axioms BitstringSieve.Mixed.DistinctRectangles.short_relation
#print axioms BitstringSieve.Mixed.DistinctRectangles.plane_counts
#print axioms BitstringSieve.Mixed.DistinctRectangles.plane_budget
#print axioms BitstringSieve.Mixed.DistinctRectangles.box_budget
#print axioms BitstringSieve.Mixed.DistinctRectangles.bad_pairs
#print axioms BitstringSieve.Mixed.DistinctRectangles.saturated
#print axioms BitstringSieve.Mixed.DistinctRectangles.unfilled
#print axioms BitstringSieve.Mixed.DistinctRectangles.prime_saving
#print axioms BitstringSieve.Mixed.DistinctRectangles.charge
#print axioms BitstringSieve.Mixed.DistinctRectangles.row_free
#print axioms BitstringSieve.Mixed.DistinctRectangles.row
#print axioms BitstringSieve.Mixed.DistinctRectangles.comparable
#print axioms BitstringSieve.Mixed.DistinctRectangles.separate
#print axioms BitstringSieve.Mixed.DistinctRectangles.separate_free
#print axioms BitstringSieve.Mixed.DistinctRectangles.separate_long
#print axioms BitstringSieve.Mixed.ReciprocalSections.orbit_total
#print axioms BitstringSieve.Mixed.ReciprocalSections.node_correction
#print axioms BitstringSieve.Mixed.ReciprocalSections.critical_chart
#print axioms BitstringSieve.Mixed.ReciprocalSections.radial_kernel
#print axioms BitstringSieve.Mixed.ReciprocalSections.block_obstruction
#print axioms BitstringSieve.Mixed.ReciprocalSections.translate_block
#print axioms BitstringSieve.Mixed.ReciprocalSections.axis_second
#print axioms BitstringSieve.Mixed.ReciprocalSections.squarefree_budget
#print axioms BitstringSieve.Mixed.ReciprocalSections.selected_cost
#print axioms BitstringSieve.Mixed.ReciprocalSections.row
#print axioms BitstringSieve.Mixed.ReciprocalSections.comparable
#print axioms BitstringSieve.Mixed.ReciprocalSections.separate
#print axioms BitstringSieve.Mixed.ReciprocalSections.separate_free
#print axioms BitstringSieve.Mixed.ReciprocalSections.separate_long
#print axioms BitstringSieve.Mixed.GapAverages.center_repetitions
#print axioms BitstringSieve.Mixed.GapAverages.recover_pair
#print axioms BitstringSieve.Mixed.GapAverages.same_direction
#print axioms BitstringSieve.Mixed.GapAverages.scalar_overlap
#print axioms BitstringSieve.Mixed.GapAverages.small_ratio
#print axioms BitstringSieve.Mixed.GapAverages.cubic_young
#print axioms BitstringSieve.Mixed.GapAverages.cubic_row
#print axioms BitstringSieve.Mixed.GapAverages.gram_fourth
#print axioms BitstringSieve.Mixed.GapAverages.analysis_fourth
#print axioms BitstringSieve.Mixed.GapAverages.gram_identity
#print axioms BitstringSieve.Mixed.GapAverages.sampling_bound
#print axioms BitstringSieve.Mixed.GapAverages.scale
#print axioms BitstringSieve.Mixed.QuarticFibres.signed_roots
#print axioms BitstringSieve.Mixed.QuarticFibres.omitted_orbits
#print axioms BitstringSieve.Mixed.QuarticFibres.transverse
#print axioms BitstringSieve.Mixed.QuarticFibres.pair_equation
#print axioms BitstringSieve.Mixed.QuarticFibres.shared_phase
#print axioms BitstringSieve.Mixed.QuarticFibres.boundary_rank
#print axioms BitstringSieve.Mixed.QuarticFibres.boundary
#print axioms BitstringSieve.Mixed.QuarticFibres.torus_count
#print axioms BitstringSieve.Mixed.QuarticFibres.elliptic_term
#print axioms BitstringSieve.Mixed.QuarticFibres.trace_mass
#print axioms BitstringSieve.Mixed.QuarticFibres.transform_energy
#print axioms BitstringSieve.Mixed.QuarticFibres.divisor_lift
#print axioms BitstringSieve.Mixed.QuarticFibres.difference_energy
#print axioms BitstringSieve.Mixed.QuarticFibres.sparse
#print axioms BitstringSieve.Mixed.QuarticFibres.sparse_exponent
#print axioms BitstringSieve.Mixed.LevelTranslates.inverse_shift
#print axioms BitstringSieve.Mixed.LevelTranslates.lift_product
#print axioms BitstringSieve.Mixed.LevelTranslates.block_cap
#print axioms BitstringSieve.Mixed.LevelTranslates.equal_frequencies
#print axioms BitstringSieve.Mixed.LevelTranslates.phase_shift
#print axioms BitstringSieve.Mixed.LevelTranslates.gram
#print axioms BitstringSieve.Mixed.LevelTranslates.test_sum
#print axioms BitstringSieve.Mixed.LevelTranslates.doubling
#print axioms BitstringSieve.Mixed.LevelTranslates.edge_cost
#print axioms BitstringSieve.Mixed.LevelTranslates.telescope
#print axioms BitstringSieve.Mixed.LevelTranslates.split_projection
#print axioms BitstringSieve.Mixed.LevelTranslates.fourth_sum
#print axioms BitstringSieve.Mixed.LevelTranslates.ambiguity_budget
#print axioms BitstringSieve.Mixed.QuarticMonodromy.triple_flip
#print axioms BitstringSieve.Mixed.QuarticMonodromy.both_signs
#print axioms BitstringSieve.Mixed.QuarticMonodromy.all_double_impossible
#print axioms BitstringSieve.Mixed.QuarticMonodromy.low_weights
#print axioms BitstringSieve.Mixed.QuarticMonodromy.infinity_trace
#print axioms BitstringSieve.Mixed.QuarticMonodromy.sparse_transform
#print axioms BitstringSieve.Mixed.QuarticMonodromy.swan_budget
#print axioms BitstringSieve.Mixed.QuarticMonodromy.exhausted
#print axioms BitstringSieve.Mixed.QuarticMonodromy.difference_fourth
#print axioms BitstringSieve.Mixed.QuarticMonodromy.block_covariance
#print axioms BitstringSieve.Mixed.QuarticMonodromy.kernel_energy
#print axioms BitstringSieve.Mixed.QuarticMonodromy.kernel_mass
#print axioms BitstringSieve.Mixed.QuarticMonodromy.covariance_error
#print axioms BitstringSieve.Mixed.RectangleOverlaps.cubes
#print axioms BitstringSieve.Mixed.RectangleOverlaps.second_shift
#print axioms BitstringSieve.Mixed.RectangleOverlaps.opposite_squares
#print axioms BitstringSieve.Mixed.RectangleOverlaps.schur
#print axioms BitstringSieve.Mixed.RectangleOverlaps.synthesis
#print axioms BitstringSieve.Mixed.RectangleOverlaps.bessel
#print axioms BitstringSieve.Mixed.RectangleOverlaps.remove_diagonal
#print axioms BitstringSieve.Mixed.RectangleOverlaps.row_squares
#print axioms BitstringSieve.Mixed.RectangleOverlaps.row_contraction
#print axioms BitstringSieve.Mixed.RectangleOverlaps.one_side
#print axioms BitstringSieve.Mixed.RectangleOverlaps.incidence
#print axioms BitstringSieve.Mixed.RectangleOverlaps.common_part
#print axioms BitstringSieve.Mixed.RectangleOverlaps.joint_weight
#print axioms BitstringSieve.Mixed.RectangleOverlaps.incidence_sum
#print axioms BitstringSieve.Mixed.RectangleOverlaps.row_error
#print axioms BitstringSieve.Mixed.RectangleOverlaps.thinning_cost
#print axioms BitstringSieve.Mixed.ProductMatrices.independent_product
#print axioms BitstringSieve.Mixed.ProductMatrices.two_edge_cover
#print axioms BitstringSieve.Mixed.ProductMatrices.stratum_cost
#print axioms BitstringSieve.Mixed.ProductMatrices.fourth_budget
#print axioms BitstringSieve.Mixed.ProductMatrices.eighth_subset
#print axioms BitstringSieve.Mixed.ProductMatrices.sixth_subset
#print axioms BitstringSieve.Mixed.ProductMatrices.scalar_orbit
#print axioms BitstringSieve.Mixed.ProductMatrices.denominator_orbits
#print axioms BitstringSieve.Mixed.ProductMatrices.slice_square
#print axioms BitstringSieve.Mixed.ProductMatrices.center
#print axioms BitstringSieve.Mixed.ProductMatrices.collision_bound
#print axioms BitstringSieve.Mixed.ProductMatrices.square_error
#print axioms BitstringSieve.Mixed.ProductMatrices.product_exponents
#print axioms BitstringSieve.Mixed.ScalarRatios.height_bound
#print axioms BitstringSieve.Mixed.ScalarRatios.fourth_subset
#print axioms BitstringSieve.Mixed.ScalarRatios.grouped_error
#print axioms BitstringSieve.Mixed.ScalarRatios.gap_change
#print axioms BitstringSieve.Mixed.ScalarRatios.cross_products
#print axioms BitstringSieve.Mixed.ScalarRatios.ratio_energy
#print axioms BitstringSieve.Mixed.ScalarRatios.product_fibres
#print axioms BitstringSieve.Mixed.ScalarRatios.ratio_cauchy
#print axioms BitstringSieve.Mixed.ScalarRatios.root_sum
#print axioms BitstringSieve.Mixed.ScalarRatios.no_symmetry
#print axioms BitstringSieve.Mixed.ScalarRatios.no_split
#print axioms BitstringSieve.Mixed.ScalarRatios.end_weights
#print axioms BitstringSieve.Mixed.ScalarRatios.rank_budget
#print axioms BitstringSieve.Mixed.ScalarRatios.ratio_exponents
#print axioms BitstringSieve.Mixed.GapCharacterMoment.finite_energy
#print axioms BitstringSieve.Mixed.GapCharacterMoment.two_origins
#print axioms BitstringSieve.Mixed.GapCharacterMoment.side_ratios
#print axioms BitstringSieve.Mixed.GapCharacterMoment.block_parity
#print axioms BitstringSieve.Mixed.GapCharacterMoment.triangular_phase
#print axioms BitstringSieve.Mixed.GapCharacterMoment.relative_map
#print axioms BitstringSieve.Mixed.GapCharacterMoment.primitive_step
#print axioms BitstringSieve.Mixed.GapCharacterMoment.residue_unique
#print axioms BitstringSieve.Mixed.GapCharacterMoment.extra_pairs
#print axioms BitstringSieve.Mixed.GapCharacterMoment.gram_expansion
#print axioms BitstringSieve.Mixed.GapCharacterMoment.gram_rows
#print axioms BitstringSieve.Mixed.GapCharacterMoment.masked_sum
#print axioms BitstringSieve.Mixed.GapCharacterMoment.amplification_cost
#print axioms BitstringSieve.Mixed.FixedTriangles.dual_fourth
#print axioms BitstringSieve.Mixed.FixedTriangles.fourth_from_second
#print axioms BitstringSieve.Mixed.FixedTriangles.restricted_square
#print axioms BitstringSieve.Mixed.FixedTriangles.ratio_polynomial
#print axioms BitstringSieve.Mixed.FixedTriangles.forced_direction
#print axioms BitstringSieve.Mixed.FixedTriangles.scaled_match
#print axioms BitstringSieve.Mixed.FixedTriangles.both_rows
#print axioms BitstringSieve.Mixed.FixedTriangles.anchored_square
#print axioms BitstringSieve.Mixed.FixedTriangles.row_gram
#print axioms BitstringSieve.Mixed.FixedTriangles.paired_product
#print axioms BitstringSieve.Mixed.FixedTriangles.main_count
#print axioms BitstringSieve.Mixed.FixedTriangles.costs
#print axioms BitstringSieve.Mixed.SharedCells.one_cell
#print axioms BitstringSieve.Mixed.SharedCells.incidence_product
#print axioms BitstringSieve.Mixed.SharedCells.covariance_duality
#print axioms BitstringSieve.Mixed.SharedCells.quadratic_bound
#print axioms BitstringSieve.Mixed.SharedCells.pair_mean
#print axioms BitstringSieve.Mixed.SharedCells.packet_bound
#print axioms BitstringSieve.Mixed.SharedCells.packet_variance
#print axioms BitstringSieve.Mixed.SharedCells.line_sum
#print axioms BitstringSieve.Mixed.SharedCells.pencil_sum
#print axioms BitstringSieve.Mixed.SharedCells.pair_weight
#print axioms BitstringSieve.Mixed.SharedCells.shared_exponents
#print axioms BitstringSieve.Mixed.LargeDeterminants.move_endpoint
#print axioms BitstringSieve.Mixed.LargeDeterminants.signed_moment
#print axioms BitstringSieve.Mixed.LargeDeterminants.eigen_term
#print axioms BitstringSieve.Mixed.LargeDeterminants.mask_error
#print axioms BitstringSieve.Mixed.LargeDeterminants.tail_energy
#print axioms BitstringSieve.Mixed.LargeDeterminants.independent_count
#print axioms BitstringSieve.Mixed.LargeDeterminants.parallel_hit
#print axioms BitstringSieve.Mixed.LargeDeterminants.centered_gram
#print axioms BitstringSieve.Mixed.LargeDeterminants.constant_part
#print axioms BitstringSieve.Mixed.LargeDeterminants.exponents
#print axioms BitstringSieve.Mixed.ConstantDirection.recover_second
#print axioms BitstringSieve.Mixed.ConstantDirection.selected_partner
#print axioms BitstringSieve.Mixed.ConstantDirection.three_phases
#print axioms BitstringSieve.Mixed.ConstantDirection.shape_exchange
#print axioms BitstringSieve.Mixed.ConstantDirection.lift_sum
#print axioms BitstringSieve.Mixed.ConstantDirection.orthogonal_sum
#print axioms BitstringSieve.Mixed.ConstantDirection.modal_identity
#print axioms BitstringSieve.Mixed.ConstantDirection.sparse_harmonics
#print axioms BitstringSieve.Mixed.ConstantDirection.alignment_budget
#print axioms BitstringSieve.Mixed.ConstantDirection.exponents
#print axioms BitstringSieve.Mixed.EvenRatios.slice_exchange
#print axioms BitstringSieve.Mixed.EvenRatios.cross_bound
#print axioms BitstringSieve.Mixed.EvenRatios.forced_ratio
#print axioms BitstringSieve.Mixed.EvenRatios.ratio_expansion
#print axioms BitstringSieve.Mixed.EvenRatios.geometric_interval
#print axioms BitstringSieve.Mixed.EvenRatios.origin_split
#print axioms BitstringSieve.Mixed.EvenRatios.simultaneous
#print axioms BitstringSieve.Mixed.EvenRatios.mean_cost
#print axioms BitstringSieve.Mixed.EvenRatios.point_mass
#print axioms BitstringSieve.Mixed.EvenRatios.window_square
#print axioms BitstringSieve.Mixed.EvenRatios.window_majorant
#print axioms BitstringSieve.Mixed.EvenRatios.exponents
#print axioms BitstringSieve.Mixed.DenominatorTwists.reciprocal
#print axioms BitstringSieve.Mixed.DenominatorTwists.invariants
#print axioms BitstringSieve.Mixed.DenominatorTwists.frequencies
#print axioms BitstringSieve.Mixed.DenominatorTwists.fibre_bound
#print axioms BitstringSieve.Mixed.DenominatorTwists.column
#print axioms BitstringSieve.Mixed.DenominatorTwists.weighted_mean
#print axioms BitstringSieve.Mixed.DenominatorTwists.product_energy
#print axioms BitstringSieve.Mixed.DenominatorTwists.two_lifts
#print axioms BitstringSieve.Mixed.DenominatorTwists.sparse
#print axioms BitstringSieve.Mixed.DenominatorTwists.exponents
#print axioms BitstringSieve.Mixed.CubicLines.quadratic_input
#print axioms BitstringSieve.Mixed.CubicLines.common_root
#print axioms BitstringSieve.Mixed.CubicLines.internal_direction
#print axioms BitstringSieve.Mixed.CubicLines.height_balance
#print axioms BitstringSieve.Mixed.CubicLines.anchored_square
#print axioms BitstringSieve.Mixed.CubicLines.anchored_cost
#print axioms BitstringSieve.Mixed.CubicLines.label_energy
#print axioms BitstringSieve.Mixed.CubicLines.matching
#print axioms BitstringSieve.Mixed.CubicLines.disjoint_expansion
#print axioms BitstringSieve.Mixed.CubicLines.square_error
#print axioms BitstringSieve.Mixed.CubicLines.incidence_bound
#print axioms BitstringSieve.Mixed.CubicLines.cycle_identity
#print axioms BitstringSieve.Mixed.CubicLines.exponents
#print axioms BitstringSieve.Mixed.CommonHeights.intercepts
#print axioms BitstringSieve.Mixed.CommonHeights.private_rows
#print axioms BitstringSieve.Mixed.CommonHeights.cubic_product
#print axioms BitstringSieve.Mixed.CommonHeights.projection
#print axioms BitstringSieve.Mixed.CommonHeights.projection_square
#print axioms BitstringSieve.Mixed.CommonHeights.centering
#print axioms BitstringSieve.Mixed.CommonHeights.deviation_cube
#print axioms BitstringSieve.Mixed.CommonHeights.degree_sum
#print axioms BitstringSieve.Mixed.CommonHeights.weighted_cube
#print axioms BitstringSieve.Mixed.CommonHeights.mixed_energy
#print axioms BitstringSieve.Mixed.CommonHeights.exponents
#print axioms BitstringSieve.Mixed.MobiusSquares.gcd_coefficient
#print axioms BitstringSieve.Mixed.MobiusSquares.primitive_mask
#print axioms BitstringSieve.Mixed.MobiusSquares.diagonal
#print axioms BitstringSieve.Mixed.MobiusSquares.phase_lift
#print axioms BitstringSieve.Mixed.MobiusSquares.orthogonal_square
#print axioms BitstringSieve.Mixed.MobiusSquares.shifted_product
#print axioms BitstringSieve.Mixed.MobiusSquares.divisor_product
#print axioms BitstringSieve.Mixed.MobiusSquares.interpolate
#print axioms BitstringSieve.Mixed.MobiusSquares.local_square
#print axioms BitstringSieve.Mixed.MobiusSquares.exponents
#print axioms BitstringSieve.Mixed.PhaseZero.anchor_injection
#print axioms BitstringSieve.Mixed.PhaseZero.recover_shape
#print axioms BitstringSieve.Mixed.PhaseZero.centered
#print axioms BitstringSieve.Mixed.PhaseZero.geometric_bound
#print axioms BitstringSieve.Mixed.PhaseZero.geometric_mean
#print axioms BitstringSieve.Mixed.PhaseZero.power_mean
#print axioms BitstringSieve.Mixed.PhaseZero.orbit_budget
#print axioms BitstringSieve.Mixed.PhaseZero.fourth_subset
#print axioms BitstringSieve.Mixed.PhaseZero.exponents
#print axioms BitstringSieve.Mixed.PrimeCosets.short_pairs
#print axioms BitstringSieve.Mixed.PrimeCosets.balance
#print axioms BitstringSieve.Mixed.PrimeCosets.absorb
#print axioms BitstringSieve.Mixed.PrimeCosets.fourth_fibres
#print axioms BitstringSieve.Mixed.PrimeCosets.coset_shift
#print axioms BitstringSieve.Mixed.PrimeCosets.center
#print axioms BitstringSieve.Mixed.PrimeCosets.sparse
#print axioms BitstringSieve.Mixed.PrimeCosets.integer_variance
#print axioms BitstringSieve.Mixed.PrimeCosets.reproduce
#print axioms BitstringSieve.Mixed.PrimeCosets.shifts
#print axioms BitstringSieve.Mixed.PrimeCosets.cube_norm
#print axioms BitstringSieve.Mixed.PrimeCosets.interval_floor
#print axioms BitstringSieve.Mixed.PrimeCosets.exponents
#print axioms BitstringSieve.Mixed.PartialTriples.orbit_zero
#print axioms BitstringSieve.Mixed.PartialTriples.partial_orbit
#print axioms BitstringSieve.Mixed.PartialTriples.conjugate_cycle
#print axioms BitstringSieve.Mixed.PartialTriples.transpose_cycle
#print axioms BitstringSieve.Mixed.PartialTriples.remove_mean
#print axioms BitstringSieve.Mixed.PartialTriples.ratio_product
#print axioms BitstringSieve.Mixed.PartialTriples.fibre_norm
#print axioms BitstringSieve.Mixed.PartialTriples.phase_square
#print axioms BitstringSieve.Mixed.PartialTriples.levels
#print axioms BitstringSieve.Mixed.PartialTriples.row_scaling
#print axioms BitstringSieve.Mixed.PartialTriples.ray_det
#print axioms BitstringSieve.Mixed.PartialTriples.ray_square
#print axioms BitstringSieve.Mixed.PartialTriples.exponents
#print axioms BitstringSieve.Mixed.DirectionCycles.weighted_cycle
#print axioms BitstringSieve.Mixed.DirectionCycles.split_edges
#print axioms BitstringSieve.Mixed.DirectionCycles.partner
#print axioms BitstringSieve.Mixed.DirectionCycles.poles
#print axioms BitstringSieve.Mixed.DirectionCycles.variance
#print axioms BitstringSieve.Mixed.DirectionCycles.expand
#print axioms BitstringSieve.Mixed.DirectionCycles.exchange
#print axioms BitstringSieve.Mixed.DirectionCycles.translate
#print axioms BitstringSieve.Mixed.DirectionCycles.homogeneous
#print axioms BitstringSieve.Mixed.DirectionCycles.gram
#print axioms BitstringSieve.Mixed.DirectionCycles.incident_mass
#print axioms BitstringSieve.Mixed.DirectionCycles.strata
#print axioms BitstringSieve.Mixed.DirectionCycles.exponents
#print axioms BitstringSieve.Mixed.DirectionLags.weighted
#print axioms BitstringSieve.Mixed.DirectionLags.first_third
#print axioms BitstringSieve.Mixed.DirectionLags.fourth_control
#print axioms BitstringSieve.Mixed.DirectionLags.scale_energy
#print axioms BitstringSieve.Mixed.DirectionLags.direction_energy
#print axioms BitstringSieve.Mixed.DirectionLags.restricted_pairs
#print axioms BitstringSieve.Mixed.DirectionLags.multiplier
#print axioms BitstringSieve.Mixed.DirectionLags.lag_sum
#print axioms BitstringSieve.Mixed.DirectionLags.lag_reverse
#print axioms BitstringSieve.Mixed.DirectionLags.lag_bound
#print axioms BitstringSieve.Mixed.DirectionLags.exponents
#print axioms BitstringSieve.Mixed.LargeHeight.three_factors
#print axioms BitstringSieve.Mixed.LargeHeight.derivative
#print axioms BitstringSieve.Mixed.LargeHeight.cubic_bound
#print axioms BitstringSieve.Mixed.LargeHeight.corners
#print axioms BitstringSieve.Mixed.LargeHeight.four_entries
#print axioms BitstringSieve.Mixed.LargeHeight.row_square
#print axioms BitstringSieve.Mixed.LargeHeight.fourth_trace
#print axioms BitstringSieve.Mixed.LargeHeight.two_samples
#print axioms BitstringSieve.Mixed.LargeHeight.truncation
#print axioms BitstringSieve.Mixed.LargeHeight.large_mass
#print axioms BitstringSieve.Mixed.LargeHeight.exponents
#print axioms BitstringSieve.Mixed.AnchorTails.shared_side
#print axioms BitstringSieve.Mixed.AnchorTails.side_remainder
#print axioms BitstringSieve.Mixed.AnchorTails.disjoint
#print axioms BitstringSieve.Mixed.AnchorTails.overlap
#print axioms BitstringSieve.Mixed.AnchorTails.strip_product
#print axioms BitstringSieve.Mixed.AnchorTails.strip_fourth
#print axioms BitstringSieve.Mixed.AnchorTails.selected
#print axioms BitstringSieve.Mixed.AnchorTails.reinforcement
#print axioms BitstringSieve.Mixed.AnchorTails.defect
#print axioms BitstringSieve.Mixed.AnchorTails.same_sign
#print axioms BitstringSieve.Mixed.AnchorTails.failed_cut
#print axioms BitstringSieve.Mixed.AnchorTails.tail
#print axioms BitstringSieve.Mixed.AnchorTails.exponents
#print axioms BitstringSieve.Mixed.CrossingCells.crossings
#print axioms BitstringSieve.Mixed.CrossingCells.pinned
#print axioms BitstringSieve.Mixed.CrossingCells.crossing_union
#print axioms BitstringSieve.Mixed.CrossingCells.product_fourth
#print axioms BitstringSieve.Mixed.CrossingCells.interpolate
#print axioms BitstringSieve.Mixed.CrossingCells.one_corner
#print axioms BitstringSieve.Mixed.CrossingCells.two_corners
#print axioms BitstringSieve.Mixed.CrossingCells.matching_cost
#print axioms BitstringSieve.Mixed.CrossingCells.half_threshold
#print axioms BitstringSieve.Mixed.CrossingCells.side_change
#print axioms BitstringSieve.Mixed.CrossingCells.exponents
#print axioms BitstringSieve.Mixed.PrivateRow.one_common
#print axioms BitstringSieve.Mixed.PrivateRow.factor
#print axioms BitstringSieve.Mixed.PrivateRow.strip
#print axioms BitstringSieve.Mixed.PrivateRow.diagonal
#print axioms BitstringSieve.Mixed.PrivateRow.exchange
#print axioms BitstringSieve.Mixed.PrivateRow.off_diagonal
#print axioms BitstringSieve.Mixed.PrivateRow.lengths
#print axioms BitstringSieve.Mixed.PrivateRow.energy_cut
#print axioms BitstringSieve.Mixed.PrivateRow.exponents
#print axioms BitstringSieve.Mixed.RowEnergyTail.distinct_columns
#print axioms BitstringSieve.Mixed.RowEnergyTail.repeated
#print axioms BitstringSieve.Mixed.RowEnergyTail.uncenter
#print axioms BitstringSieve.Mixed.RowEnergyTail.selected
#print axioms BitstringSieve.Mixed.RowEnergyTail.cubic
#print axioms BitstringSieve.Mixed.RowEnergyTail.upper_cut
#print axioms BitstringSieve.Mixed.RowEnergyTail.concentrated
#print axioms BitstringSieve.Mixed.RowEnergyTail.exponents
#print axioms BitstringSieve.Mixed.TwoRootTail.positive_cube
#print axioms BitstringSieve.Mixed.TwoRootTail.distinct_roots
#print axioms BitstringSieve.Mixed.TwoRootTail.remove_edge
#print axioms BitstringSieve.Mixed.TwoRootTail.split_paths
#print axioms BitstringSieve.Mixed.TwoRootTail.paths_sq
#print axioms BitstringSieve.Mixed.TwoRootTail.square_error
#print axioms BitstringSieve.Mixed.TwoRootTail.five_factors
#print axioms BitstringSieve.Mixed.TwoRootTail.unequal
#print axioms BitstringSieve.Mixed.TwoRootTail.tenth_factor
#print axioms BitstringSieve.Mixed.TwoRootTail.exponents
#print axioms BitstringSieve.Mixed.AlignedEdges.translate
#print axioms BitstringSieve.Mixed.AlignedEdges.collision
#print axioms BitstringSieve.Mixed.AlignedEdges.forced_direction
#print axioms BitstringSieve.Mixed.AlignedEdges.reciprocal_fiber
#print axioms BitstringSieve.Mixed.AlignedEdges.interpolate
#print axioms BitstringSieve.Mixed.AlignedEdges.fourth_cut
#print axioms BitstringSieve.Mixed.AlignedEdges.pair_power
#print axioms BitstringSieve.Mixed.AlignedEdges.exponents
#print axioms BitstringSieve.Mixed.AnchorPin.strip
#print axioms BitstringSieve.Mixed.AnchorPin.centered
#print axioms BitstringSieve.Mixed.AnchorPin.telescope
#print axioms BitstringSieve.Mixed.AnchorPin.psd_pairing
#print axioms BitstringSieve.Mixed.AnchorPin.schur
#print axioms BitstringSieve.Mixed.AnchorPin.split
#print axioms BitstringSieve.Mixed.AnchorPin.row_cut
#print axioms BitstringSieve.Mixed.AnchorPin.exponents
#print axioms BitstringSieve.Mixed.SlopeSquares.row_pair
#print axioms BitstringSieve.Mixed.SlopeSquares.four_cycle
#print axioms BitstringSieve.Mixed.SlopeSquares.exchange
#print axioms BitstringSieve.Mixed.SlopeSquares.dominate
#print axioms BitstringSieve.Mixed.SlopeSquares.excess
#print axioms BitstringSieve.Mixed.SlopeSquares.mixed
#print axioms BitstringSieve.Mixed.SlopeSquares.exponents
#print axioms BitstringSieve.Mixed.CubicRotations.orbit
#print axioms BitstringSieve.Mixed.CubicRotations.odd_member
#print axioms BitstringSieve.Mixed.CubicRotations.edges
#print axioms BitstringSieve.Mixed.CubicRotations.tail_card
#print axioms BitstringSieve.Mixed.CubicRotations.combine
#print axioms BitstringSieve.Mixed.CubicRotations.centered_square
#print axioms BitstringSieve.Mixed.CubicRotations.interpolation
#print axioms BitstringSieve.Mixed.CubicRotations.exponents
#print axioms BitstringSieve.Mixed.NumeratorSums.frequency
#print axioms BitstringSieve.Mixed.NumeratorSums.difference
#print axioms BitstringSieve.Mixed.NumeratorSums.split
#print axioms BitstringSieve.Mixed.NumeratorSums.leaf
#print axioms BitstringSieve.Mixed.NumeratorSums.three
#print axioms BitstringSieve.Mixed.NumeratorSums.four
#print axioms BitstringSieve.Mixed.NumeratorSums.remove_pairs
#print axioms BitstringSieve.Mixed.NumeratorSums.one_sided
#print axioms BitstringSieve.Mixed.NumeratorSums.subsample
#print axioms BitstringSieve.Mixed.NumeratorSums.subsample_variance
#print axioms BitstringSieve.Mixed.NumeratorSums.exponents
#print axioms BitstringSieve.Mixed.FourfoldRelations.row_fourth
#print axioms BitstringSieve.Mixed.FourfoldRelations.root_moment
#print axioms BitstringSieve.Mixed.FourfoldRelations.pair_mass
#print axioms BitstringSieve.Mixed.FourfoldRelations.four_mass
#print axioms BitstringSieve.Mixed.FourfoldRelations.matching
#print axioms BitstringSieve.Mixed.FourfoldRelations.absorb
#print axioms BitstringSieve.Mixed.FourfoldRelations.exponents
#print axioms BitstringSieve.Mixed.OrbitNorms.occupancy
#print axioms BitstringSieve.Mixed.OrbitNorms.cubic
#print axioms BitstringSieve.Mixed.OrbitNorms.scales
#print axioms BitstringSieve.Mixed.OrbitNorms.norm_bounds
#print axioms BitstringSieve.Mixed.OrbitNorms.fiber
#print axioms BitstringSieve.Mixed.OrbitNorms.ranks
#print axioms BitstringSieve.Mixed.OrbitNorms.far_square
#print axioms BitstringSieve.Mixed.OrbitNorms.balance
#print axioms BitstringSieve.Mixed.OrbitNorms.exponents
#print axioms BitstringSieve.EvenPairs.residual_support
#print axioms BitstringSieve.EvenPairs.split_score
#print axioms BitstringSieve.EvenPairs.prime_mass
#print axioms BitstringSieve.EvenPairs.identity
#print axioms BitstringSieve.EvenPairs.twin_iff
#print axioms BitstringSieve.EvenPairs.tail
#print axioms BitstringSieve.EvenPairs.margin
#print axioms BitstringSieve.ThreeOrMore.one_block
#print axioms BitstringSieve.ThreeOrMore.two_blocks
#print axioms BitstringSieve.ThreeOrMore.three_interior
#print axioms BitstringSieve.ThreeOrMore.too_large
#print axioms BitstringSieve.ThreeOrMore.support
#print axioms BitstringSieve.ThreeOrMore.transfer
#print axioms BitstringSieve.ThreeOrMore.twin_iff
#print axioms BitstringSieve.ThreeOrMore.margin
#print axioms BitstringSieve.HybridSigns.zero
#print axioms BitstringSieve.HybridSigns.formula
#print axioms BitstringSieve.HybridSigns.coefficients
#print axioms BitstringSieve.HybridSigns.signed_tail
#print axioms BitstringSieve.HybridSigns.tail_limit
#print axioms BitstringSieve.HybridSigns.unsigned
#print axioms BitstringSieve.HybridSigns.sine_kernel
#print axioms BitstringSieve.HybridSigns.log_kernel
#print axioms BitstringSieve.CompositeTuples.support
#print axioms BitstringSieve.CompositeTuples.one_prime
#print axioms BitstringSieve.CompositeTuples.point
#print axioms BitstringSieve.CompositeTuples.transfer
#print axioms BitstringSieve.CompositeTuples.hardyLittlewood_iff
#print axioms BitstringSieve.CompositeTuples.crossing
#print axioms BitstringSieve.CompositeTuples.small_shift
#print axioms BitstringSieve.CompositeTuples.exponents
#print axioms BitstringSieve.PatternMasks.all_ones
#print axioms BitstringSieve.PatternMasks.mass_nonneg
#print axioms BitstringSieve.PatternMasks.subsets
#print axioms BitstringSieve.PatternMasks.marginal
#print axioms BitstringSieve.PatternMasks.normalized
#print axioms BitstringSieve.PatternMasks.joint
#print axioms BitstringSieve.ProperProducts.member_le
#print axioms BitstringSieve.ProperProducts.overlap
#print axioms BitstringSieve.ProperProducts.partition
#print axioms BitstringSieve.ProperProducts.another
#print axioms BitstringSieve.CentralDivisors.positive_hits
#print axioms BitstringSieve.CentralDivisors.block
#print axioms BitstringSieve.CentralDivisors.one_bad
#print axioms BitstringSieve.CentralDivisors.square_exponents
#print axioms BitstringSieve.CentralDivisors.rectangle_exponents
#print axioms BitstringSieve.CentralDivisors.tiers
#print axioms BitstringSieve.CentralDivisors.split
#print axioms BitstringSieve.CentralDivisors.character_cost
#print axioms BitstringSieve.CentralDivisors.extra_exponents
#print axioms BitstringSieve.CentralDivisors.extra_tiers
#print axioms BitstringSieve.RoughInverse.sift_apply
#print axioms BitstringSieve.RoughInverse.sift_mul
#print axioms BitstringSieve.RoughInverse.inverse
#print axioms BitstringSieve.RoughInverse.vanishes
#print axioms BitstringSieve.RoughInverse.group_identity
#print axioms BitstringSieve.RoughInverse.split
#print axioms BitstringSieve.RoughInverse.cutoff
#print axioms BitstringSieve.RoughInverse.extra_cutoff
#print axioms BitstringSieve.RoughInverse.tiers
#print axioms BitstringSieve.RoughInverse.pair_term
#print axioms BitstringSieve.RoughInverse.half_identity
#print axioms BitstringSieve.RoughInverse.half_prime
#print axioms BitstringSieve.RoughInverse.progression
#print axioms BitstringSieve.QuarterFactors.first_order
#print axioms BitstringSieve.QuarterFactors.reciprocal
#print axioms BitstringSieve.QuarterFactors.collect_terms
#print axioms BitstringSieve.QuarterFactors.decomposition
#print axioms BitstringSieve.QuarterFactors.pair
#print axioms BitstringSieve.QuarterFactors.ranges
#print axioms BitstringSieve.QuarterFactors.moving
#print axioms BitstringSieve.QuarterFactors.counts
#print axioms BitstringSieve.QuarterFactors.first_crossing
#print axioms BitstringSieve.QuarterFactors.collapse
#print axioms BitstringSieve.QuarterFactors.weights
#print axioms BitstringSieve.DominantDivisor.choices_eq
#print axioms BitstringSieve.DominantDivisor.corrected_zero
#print axioms BitstringSieve.DominantDivisor.active
#print axioms BitstringSieve.DominantDivisor.small_modulus
#print axioms BitstringSieve.DominantDivisor.comparable
#print axioms BitstringSieve.DominantDivisor.pair_coverage
#print axioms BitstringSieve.DominantDivisor.order_switch
#print axioms BitstringSieve.DominantDivisor.transition
#print axioms BitstringSieve.DominantDivisor.two_errors
#print axioms BitstringSieve.DominantDivisor.prime_zero
#print axioms BitstringSieve.DominantDivisor.two_positions
#print axioms BitstringSieve.DominantDivisor.remove_long
#print axioms BitstringSieve.DominantDivisor.short_expansion
#print axioms BitstringSieve.DominantDivisor.integer_weight
#print axioms BitstringSieve.DominantDivisor.two_failures
#print axioms BitstringSieve.DominantDivisor.integer_transfer
#print axioms BitstringSieve.ThreePrimeRegion.box
#print axioms BitstringSieve.ThreePrimeRegion.shape
#print axioms BitstringSieve.ThreePrimeRegion.slack
#print axioms BitstringSieve.ThreePrimeRegion.completion
#print axioms BitstringSieve.ThreePrimeRegion.cofactor_prime
#print axioms BitstringSieve.ThreePrimeRegion.untouched
#print axioms BitstringSieve.ThreePrimeRegion.sieve_box
#print axioms BitstringSieve.ThreePrimeRegion.longer_completion
#print axioms BitstringSieve.ThreePrimeRegion.vector_lower
#print axioms BitstringSieve.ThreePrimeRegion.penalty_aux
#print axioms BitstringSieve.ThreePrimeRegion.penalty
#print axioms BitstringSieve.ThreePrimeRegion.chord
#print axioms BitstringSieve.ThreePrimeRegion.positive_margin
#print axioms BitstringSieve.ThreePrimeRegion.two_changes
#print axioms BitstringSieve.ThreePrimeRegion.convolution
#print axioms BitstringSieve.ThreePrimeRegion.small_part
#print axioms BitstringSieve.ThreePrimeRegion.seven_penalty
#print axioms BitstringSieve.ThreePrimeRegion.single_margin

#print axioms BitstringSieve.OrderedCorrection.smaller
#print axioms BitstringSieve.OrderedCorrection.sizes
#print axioms BitstringSieve.OrderedCorrection.inputs
#print axioms BitstringSieve.OrderedCorrection.remove_prime
#print axioms BitstringSieve.OrderedCorrection.support_pow
#print axioms BitstringSieve.OrderedCorrection.restore

#print axioms BitstringSieve.GroupedFactors.inactive
#print axioms BitstringSieve.GroupedFactors.stable
#print axioms BitstringSieve.GroupedFactors.restore
#print axioms BitstringSieve.GroupedFactors.short_unit
#print axioms BitstringSieve.GroupedFactors.cancel
#print axioms BitstringSieve.GroupedFactors.rounded
#print axioms BitstringSieve.GroupedFactors.previous
#print axioms BitstringSieve.GroupedFactors.sizes
#print axioms BitstringSieve.GroupedFactors.inputs
#print axioms BitstringSieve.GroupedFactors.ceiling
#print axioms BitstringSieve.GroupedFactors.roundedP
#print axioms BitstringSieve.GroupedFactors.sizesP
#print axioms BitstringSieve.GroupedFactors.inputsP
#print axioms BitstringSieve.GroupedFactors.ceilingP
#print axioms BitstringSieve.GroupedFactors.stopped
#print axioms BitstringSieve.GroupedFactors.cancel_both

#print axioms BitstringSieve.DivisorObstruction.hidden_labels
#print axioms BitstringSieve.DivisorObstruction.triple
#print axioms BitstringSieve.DivisorObstruction.exposure
#print axioms BitstringSieve.DivisorObstruction.separated
#print axioms BitstringSieve.DivisorObstruction.invisible
#print axioms BitstringSieve.DivisorObstruction.positive
#print axioms BitstringSieve.DivisorObstruction.detectable
#print axioms BitstringSieve.DivisorObstruction.absolute_bound

#print axioms BitstringSieve.RoughBlocks.empty
#print axioms BitstringSieve.RoughBlocks.complete
#print axioms BitstringSieve.RoughBlocks.size
#print axioms BitstringSieve.RoughBlocks.product_size
#print axioms BitstringSieve.RoughBlocks.last_failure
#print axioms BitstringSieve.RoughBlocks.transfer
#print axioms BitstringSieve.RoughBlocks.mixed_margins

#print axioms BitstringSieve.PositivePairs.orbit
#print axioms BitstringSieve.PositivePairs.positive
#print axioms BitstringSieve.PositivePairs.cutoff
#print axioms BitstringSieve.PositivePairs.dispersion
#print axioms BitstringSieve.PositivePairs.penalty
#print axioms BitstringSieve.PositivePairs.margin
#print axioms BitstringSieve.PositivePairs.comparison
#print axioms BitstringSieve.PositivePairs.nonnegative
#print axioms BitstringSieve.PositivePairs.small_flip
#print axioms BitstringSieve.PositivePairs.one_small
#print axioms BitstringSieve.PositivePairs.central
#print axioms BitstringSieve.PositivePairs.short_pair
#print axioms BitstringSieve.PositivePairs.square

#print axioms BitstringSieve.ProfileBias.local_sign
#print axioms BitstringSieve.ProfileBias.separate
#print axioms BitstringSieve.ProfileBias.pair
#print axioms BitstringSieve.ProfileBias.normalization
#print axioms BitstringSieve.ProfileBias.diagonal
#print axioms BitstringSieve.ProfileBias.large
#print axioms BitstringSieve.ProfileBias.bias
#print axioms BitstringSieve.ProfileBias.affine_zero
#print axioms BitstringSieve.ProfileBias.two_primes

#print axioms BitstringSieve.TwoLargeCounts.roles
#print axioms BitstringSieve.TwoLargeCounts.local_bound
#print axioms BitstringSieve.TwoLargeCounts.difference
#print axioms BitstringSieve.TwoLargeCounts.high_pair
#print axioms BitstringSieve.TwoLargeCounts.exponents

#print axioms BitstringSieve.LowPositive.positive
#print axioms BitstringSieve.LowPositive.unchanged
#print axioms BitstringSieve.LowPositive.error
#print axioms BitstringSieve.LowPositive.large_prime
#print axioms BitstringSieve.LowPositive.room
#print axioms BitstringSieve.LowPositive.forced

#print axioms BitstringSieve.RoughSigns.energy
#print axioms BitstringSieve.RoughSigns.signs
#print axioms BitstringSieve.RoughSigns.kernel
#print axioms BitstringSieve.RoughSigns.phase
#print axioms BitstringSieve.RoughSigns.edge
#print axioms BitstringSieve.RoughSigns.wrong_sign
#print axioms BitstringSieve.RoughSigns.scales

#print axioms BitstringSieve.OvertoneLedger.powerset_sum
#print axioms BitstringSieve.OvertoneLedger.tau_eq
#print axioms BitstringSieve.OvertoneLedger.tau3_eq
#print axioms BitstringSieve.OvertoneLedger.few
#print axioms BitstringSieve.OvertoneLedger.prime_iff_single
#print axioms BitstringSieve.OvertoneLedger.ledger
#print axioms BitstringSieve.OvertoneLedger.pointwise
#print axioms BitstringSieve.OvertoneLedger.divisor_test
#print axioms BitstringSieve.OvertoneLedger.positive
#print axioms BitstringSieve.OvertoneLedger.supply

#print axioms BitstringSieve.SwitchedSemiprimes.first_two
#print axioms BitstringSieve.SwitchedSemiprimes.least_factor
#print axioms BitstringSieve.SwitchedSemiprimes.semiprime_iff
#print axioms BitstringSieve.SwitchedSemiprimes.switch
#print axioms BitstringSieve.SwitchedSemiprimes.coprime
#print axioms BitstringSieve.SwitchedSemiprimes.progression
#print axioms BitstringSieve.SwitchedSemiprimes.lift_test
#print axioms BitstringSieve.SwitchedSemiprimes.short_prime
#print axioms BitstringSieve.SwitchedSemiprimes.interior_primes
#print axioms BitstringSieve.SwitchedSemiprimes.short_progression
#print axioms BitstringSieve.SwitchedSemiprimes.square_identity
#print axioms BitstringSieve.SwitchedSemiprimes.upper_sieve
#print axioms BitstringSieve.SwitchedSemiprimes.upper_with_error
#print axioms BitstringSieve.SwitchedSemiprimes.progression_bound
#print axioms BitstringSieve.SwitchedSemiprimes.local_density

#print axioms BitstringSieve.AbsentDivisors.mem_choices
#print axioms BitstringSieve.AbsentDivisors.empty_below_root
#print axioms BitstringSieve.AbsentDivisors.automatic_cut
#print axioms BitstringSieve.AbsentDivisors.band_iff
#print axioms BitstringSieve.AbsentDivisors.rectangle
#print axioms BitstringSieve.AbsentDivisors.lifted
#print axioms BitstringSieve.AbsentDivisors.rough_tests
#print axioms BitstringSieve.AbsentDivisors.accounting
#print axioms BitstringSieve.AbsentDivisors.lower
#print axioms BitstringSieve.AbsentDivisors.band_replacement
#print axioms BitstringSieve.AbsentDivisors.fraction
#print axioms BitstringSieve.AbsentDivisors.local_orthogonal
#print axioms BitstringSieve.AbsentDivisors.density
#print axioms BitstringSieve.AbsentDivisors.total_weight
#print axioms BitstringSieve.AbsentDivisors.tensor_orthogonal
#print axioms BitstringSieve.AbsentDivisors.square_bound
#print axioms BitstringSieve.AbsentDivisors.absence_bound

#print axioms BitstringSieve.WideDivisors.lift_pair
#print axioms BitstringSieve.WideDivisors.cover
#print axioms BitstringSieve.WideDivisors.no_hit
#print axioms BitstringSieve.WideDivisors.pair_cube
#print axioms BitstringSieve.WideDivisors.middle
#print axioms BitstringSieve.WideDivisors.safe_from_scale
#print axioms BitstringSieve.WideDivisors.least
#print axioms BitstringSieve.WideDivisors.double_iff
#print axioms BitstringSieve.WideDivisors.reverse_interval
#print axioms BitstringSieve.WideDivisors.ordered
#print axioms BitstringSieve.WideDivisors.reflected
#print axioms BitstringSieve.WideDivisors.scale_credit
#print axioms BitstringSieve.WideDivisors.exceptional
#print axioms BitstringSieve.WideDivisors.retained

#print axioms BitstringSieve.HitSplits.prefix_completions
#print axioms BitstringSieve.HitSplits.comparable
#print axioms BitstringSieve.HitSplits.prefix_trans
#print axioms BitstringSieve.HitSplits.kept_rosser
#print axioms BitstringSieve.HitSplits.full
#print axioms BitstringSieve.HitSplits.stopped
#print axioms BitstringSieve.HitSplits.prefix_identity
#print axioms BitstringSieve.HitSplits.majorant
#print axioms BitstringSieve.HitSplits.restrict_main
#print axioms BitstringSieve.HitSplits.once
#print axioms BitstringSieve.HitSplits.multiplicity
#print axioms BitstringSieve.HitSplits.live_le
#print axioms BitstringSieve.HitSplits.transfer
#print axioms BitstringSieve.HitSplits.test_range
#print axioms BitstringSieve.HitSplits.test_zero
#print axioms BitstringSieve.HitSplits.hit_bound
#print axioms BitstringSieve.HitSplits.signed_cost
#print axioms BitstringSieve.HitSplits.wide_target
#print axioms BitstringSieve.HitSplits.modulus_slack
#print axioms BitstringSieve.HitSplits.short_factor

#print axioms BitstringSieve.JointSieve.hits_bounds
#print axioms BitstringSieve.JointSieve.four_hits
#print axioms BitstringSieve.JointSieve.local_classify
#print axioms BitstringSieve.JointSieve.binary_table
#print axioms BitstringSieve.JointSieve.cancels
#print axioms BitstringSieve.JointSieve.semiprime_row
#print axioms BitstringSieve.JointSieve.semiprime_zero
#print axioms BitstringSieve.JointSieve.switch_test
#print axioms BitstringSieve.JointSieve.local_bound
#print axioms BitstringSieve.JointSieve.local_supply

#print axioms BitstringSieve.OrderedTrials.mem_edges
#print axioms BitstringSieve.OrderedTrials.test_product
#print axioms BitstringSieve.OrderedTrials.edge_divisor
#print axioms BitstringSieve.OrderedTrials.leftover
#print axioms BitstringSieve.OrderedTrials.pair_unique
#print axioms BitstringSieve.OrderedTrials.inject_leftover
#print axioms BitstringSieve.OrderedTrials.in_union
#print axioms BitstringSieve.OrderedTrials.composite_bound
#print axioms BitstringSieve.OrderedTrials.prime_shape
#print axioms BitstringSieve.OrderedTrials.triangle
#print axioms BitstringSieve.OrderedTrials.triangle_bound
#print axioms BitstringSieve.OrderedTrials.long_bound
#print axioms BitstringSieve.OrderedTrials.edge_count
#print axioms BitstringSieve.OrderedTrials.partition
#print axioms BitstringSieve.OrderedTrials.ordered_bound
#print axioms BitstringSieve.OrderedTrials.mixed_bound
#print axioms BitstringSieve.OrderedTrials.short_le
#print axioms BitstringSieve.OrderedTrials.lower_bound
#print axioms BitstringSieve.OrderedTrials.supply
#print axioms BitstringSieve.OrderedTrials.exclusion
#print axioms BitstringSieve.OrderedTrials.reflected
#print axioms BitstringSieve.OrderedTrials.directed
#print axioms BitstringSieve.OrderedTrials.both_orders

#print axioms BitstringSieve.CompanionCounts.cell_bounds
#print axioms BitstringSieve.CompanionCounts.width
#print axioms BitstringSieve.CompanionCounts.regroup
#print axioms BitstringSieve.CompanionCounts.gap
#print axioms BitstringSieve.CompanionCounts.same_interval
#print axioms BitstringSieve.CompanionCounts.trial_count
#print axioms BitstringSieve.CompanionCounts.left_bound
#print axioms BitstringSieve.CompanionCounts.right_bound
#print axioms BitstringSieve.CompanionCounts.left_product
#print axioms BitstringSieve.CompanionCounts.right_product
#print axioms BitstringSieve.CompanionCounts.switch_count
#print axioms BitstringSieve.CompanionCounts.direct_identity
#print axioms BitstringSieve.CompanionCounts.marked_bound
#print axioms BitstringSieve.CompanionCounts.companion_bound
#print axioms BitstringSieve.CompanionCounts.isolated
#print axioms BitstringSieve.CompanionCounts.semiprime_zero
#print axioms BitstringSieve.CompanionCounts.trial_divisor
#print axioms BitstringSieve.CompanionCounts.all_marks
#print axioms BitstringSieve.CompanionCounts.top_two
#print axioms BitstringSieve.CompanionCounts.filtered_bound
#print axioms BitstringSieve.CompanionCounts.filtered_identity
#print axioms BitstringSieve.CompanionCounts.cost_identity
#print axioms BitstringSieve.CompanionCounts.interval
#print axioms BitstringSieve.CompanionCounts.filtered_interval
#print axioms BitstringSieve.CompanionCounts.upper_identity
#print axioms BitstringSieve.CompanionCounts.row_identity
#print axioms BitstringSieve.CompanionCounts.score_bounds
#print axioms BitstringSieve.CompanionCounts.lower_bound
#print axioms BitstringSieve.CompanionCounts.supply
#print axioms BitstringSieve.CompanionCounts.interval_gap

#print axioms BitstringSieve.EmptyGroups.mark_cube
#print axioms BitstringSieve.EmptyGroups.two_marks
#print axioms BitstringSieve.EmptyGroups.group_bounds
#print axioms BitstringSieve.EmptyGroups.no_prime
#print axioms BitstringSieve.EmptyGroups.exact_triangle
#print axioms BitstringSieve.EmptyGroups.exact_cost
#print axioms BitstringSieve.EmptyGroups.charge
#print axioms BitstringSieve.EmptyGroups.one_side
#print axioms BitstringSieve.EmptyGroups.joint
#print axioms BitstringSieve.EmptyGroups.mark_lower
#print axioms BitstringSieve.EmptyGroups.old_score
#print axioms BitstringSieve.EmptyGroups.short_certificate
#print axioms BitstringSieve.EmptyGroups.five
#print axioms BitstringSieve.EmptyGroups.credit_table
#print axioms BitstringSieve.EmptyGroups.credit_identity
#print axioms BitstringSieve.EmptyGroups.restored
#print axioms BitstringSieve.EmptyGroups.prime_formula
#print axioms BitstringSieve.EmptyGroups.margins

#print axioms BitstringSieve.AdjacentRecovery.row_cap
#print axioms BitstringSieve.AdjacentRecovery.force_two
#print axioms BitstringSieve.AdjacentRecovery.four_primes
#print axioms BitstringSieve.AdjacentRecovery.hit
#print axioms BitstringSieve.AdjacentRecovery.four_composite
#print axioms BitstringSieve.AdjacentRecovery.full_recovery
#print axioms BitstringSieve.AdjacentRecovery.squeeze
#print axioms BitstringSieve.AdjacentRecovery.grouped_recovery
#print axioms BitstringSieve.AdjacentRecovery.cofactor_unique
#print axioms BitstringSieve.AdjacentRecovery.spaced_unique
#print axioms BitstringSieve.AdjacentRecovery.twin_coprime
#print axioms BitstringSieve.AdjacentRecovery.match_sums
#print axioms BitstringSieve.AdjacentRecovery.degree_table
#print axioms BitstringSieve.AdjacentRecovery.split_product
#print axioms BitstringSieve.AdjacentRecovery.distribution_window
#print axioms BitstringSieve.AdjacentRecovery.numerical_constant
#print axioms BitstringSieve.AdjacentRecovery.split_lower
#print axioms BitstringSieve.AdjacentRecovery.protected_marks
#print axioms BitstringSieve.AdjacentRecovery.corrected_score

#print axioms BitstringSieve.CofactorSieve.include_old
#print axioms BitstringSieve.CofactorSieve.factor_count
#print axioms BitstringSieve.CofactorSieve.trial_range
#print axioms BitstringSieve.CofactorSieve.semi_trial
#print axioms BitstringSieve.CofactorSieve.classify
#print axioms BitstringSieve.CofactorSieve.pair_test
#print axioms BitstringSieve.CofactorSieve.all_trials
#print axioms BitstringSieve.CofactorSieve.high_empty
#print axioms BitstringSieve.CofactorSieve.pair_population
#print axioms BitstringSieve.CofactorSieve.rect
#print axioms BitstringSieve.CofactorSieve.bonus_cap
#print axioms BitstringSieve.CofactorSieve.slots
#print axioms BitstringSieve.CofactorSieve.wide_table
#print axioms BitstringSieve.CofactorSieve.wide_bound
#print axioms BitstringSieve.CofactorSieve.sub_bonus
#print axioms BitstringSieve.CofactorSieve.balanced
#print axioms BitstringSieve.CofactorSieve.three_cap
#print axioms BitstringSieve.CofactorSieve.split_table
#print axioms BitstringSieve.CofactorSieve.split_cap
#print axioms BitstringSieve.CofactorSieve.split_bound
#print axioms BitstringSieve.CofactorSieve.local_gain
#print axioms BitstringSieve.CofactorSieve.original_table
#print axioms BitstringSieve.CofactorSieve.original_gain
#print axioms BitstringSieve.CofactorSieve.corrected_bound
#print axioms BitstringSieve.CofactorSieve.total_bound
#print axioms BitstringSieve.CofactorSieve.improvement
#print axioms BitstringSieve.CofactorSieve.ordered_test
#print axioms BitstringSieve.CofactorSieve.witness
#print axioms BitstringSieve.CofactorSieve.linear_bound
#print axioms BitstringSieve.CofactorSieve.supply
#print axioms BitstringSieve.CofactorSieve.window
#print axioms BitstringSieve.CofactorSieve.cutoff_limit
#print axioms BitstringSieve.CofactorSieve.constant_check
#print axioms BitstringSieve.CofactorSieve.no_pair
#print axioms BitstringSieve.CofactorSieve.four_price
#print axioms BitstringSieve.CofactorSieve.tag_price
#print axioms BitstringSieve.CofactorSieve.tag_bound
#print axioms BitstringSieve.CofactorSieve.strip_transfer
#print axioms BitstringSieve.CofactorSieve.strip_window
#print axioms BitstringSieve.CofactorSieve.strip_constant

#print axioms BitstringSieve.ParitySieve.raw_hit
#print axioms BitstringSieve.ParitySieve.signed_misses
#print axioms BitstringSieve.ParitySieve.recombine
#print axioms BitstringSieve.ParitySieve.expand
#print axioms BitstringSieve.ParitySieve.unit_sum
#print axioms BitstringSieve.ParitySieve.unit_expand
#print axioms BitstringSieve.ParitySieve.cell_sum
#print axioms BitstringSieve.ParitySieve.cell_expand
#print axioms BitstringSieve.ParitySieve.forward
#print axioms BitstringSieve.ParitySieve.inverse
#print axioms BitstringSieve.ParitySieve.decompose
#print axioms BitstringSieve.ParitySieve.mod_mono
#print axioms BitstringSieve.ParitySieve.high_zero
#print axioms BitstringSieve.ParitySieve.high_range
#print axioms BitstringSieve.ParitySieve.blend_split
#print axioms BitstringSieve.ParitySieve.transfer
#print axioms BitstringSieve.ParitySieve.distribution
#print axioms BitstringSieve.ParitySieve.sector
#print axioms BitstringSieve.ParitySieve.split_cut
#print axioms BitstringSieve.ParitySieve.sieve_margin
#print axioms BitstringSieve.ParitySieve.upper_transfer
#print axioms BitstringSieve.ParitySieve.positive_supply
#print axioms BitstringSieve.ParitySieve.complement_bound
#print axioms BitstringSieve.ParitySieve.complement_constant
#print axioms BitstringSieve.ParitySieve.level_room
#print axioms BitstringSieve.ParitySieve.residual_sub
#print axioms BitstringSieve.ParitySieve.alternating
#print axioms BitstringSieve.ParitySieve.even_cover
#print axioms BitstringSieve.ParitySieve.diagonalize
#print axioms BitstringSieve.ParitySieve.disjoint_sign
#print axioms BitstringSieve.ParitySieve.model_ratio

#print axioms BitstringSieve.BandCorrelation.two_primes
#print axioms BitstringSieve.BandCorrelation.separation
#print axioms BitstringSieve.BandCorrelation.local_correction
#print axioms BitstringSieve.BandCorrelation.parity_range
#print axioms BitstringSieve.BandCorrelation.negative_budget
#print axioms BitstringSieve.BandCorrelation.fiber_card
#print axioms BitstringSieve.BandCorrelation.weighted_loss
#print axioms BitstringSieve.BandCorrelation.single_test
#print axioms BitstringSieve.BandCorrelation.affine
#print axioms BitstringSieve.BandCorrelation.dominate
#print axioms BitstringSieve.BandCorrelation.correlation
#print axioms BitstringSieve.BandCorrelation.forbid
#print axioms BitstringSieve.BandCorrelation.upper_reverse
#print axioms BitstringSieve.BandCorrelation.reverse_room
#print axioms BitstringSieve.BandCorrelation.reverse_density
#print axioms BitstringSieve.BandCorrelation.log_band
#print axioms BitstringSieve.BandCorrelation.rough_mass
#print axioms BitstringSieve.BandCorrelation.reciprocal
#print axioms BitstringSieve.BandCorrelation.ratio_check
#print axioms BitstringSieve.BandCorrelation.final_bounds
#print axioms BitstringSieve.BandCorrelation.count_loss
#print axioms BitstringSieve.BandCorrelation.subset_floor
#print axioms BitstringSieve.BandCorrelation.force_positive

#print axioms BitstringSieve.FactorContrast.three_primes
#print axioms BitstringSieve.FactorContrast.affine_range
#print axioms BitstringSieve.FactorContrast.calibrate
#print axioms BitstringSieve.FactorContrast.isolated
#print axioms BitstringSieve.FactorContrast.bad_columns
#print axioms BitstringSieve.FactorContrast.common_subset
#print axioms BitstringSieve.FactorContrast.sparse_rows
#print axioms BitstringSieve.FactorContrast.rough_floor
#print axioms BitstringSieve.FactorContrast.extra_pairs
#print axioms BitstringSieve.FactorContrast.center
#print axioms BitstringSieve.FactorContrast.subtract
#print axioms BitstringSieve.FactorContrast.short_test
#print axioms BitstringSieve.FactorContrast.transfer
#print axioms BitstringSieve.FactorContrast.thresholds
#print axioms BitstringSieve.FactorContrast.triple_region
#print axioms BitstringSieve.FactorContrast.quadruple_region
#print axioms BitstringSieve.FactorContrast.triple_product
#print axioms BitstringSieve.FactorContrast.quadruple_product
#print axioms BitstringSieve.FactorContrast.volumes
#print axioms BitstringSieve.FactorContrast.pair_cost
#print axioms BitstringSieve.FactorContrast.band_bound
#print axioms BitstringSieve.FactorContrast.full_bound

#print axioms BitstringSieve.NoBandHit.none_iff
#print axioms BitstringSieve.NoBandHit.union_bound
#print axioms BitstringSieve.NoBandHit.split
#print axioms BitstringSieve.NoBandHit.sieve_point
#print axioms BitstringSieve.NoBandHit.sieve_sum
#print axioms BitstringSieve.NoBandHit.single_reduction
#print axioms BitstringSieve.NoBandHit.release
#print axioms BitstringSieve.NoBandHit.lower_room
#print axioms BitstringSieve.NoBandHit.upper_room
#print axioms BitstringSieve.NoBandHit.original_room
#print axioms BitstringSieve.NoBandHit.top_obstruction
#print axioms BitstringSieve.NoBandHit.exchanged_room
#print axioms BitstringSieve.NoBandHit.proposed_level
#print axioms BitstringSieve.NoBandHit.integral_kernel
#print axioms BitstringSieve.NoBandHit.log_minor
#print axioms BitstringSieve.NoBandHit.rough_lower
#print axioms BitstringSieve.NoBandHit.first_cell
#print axioms BitstringSieve.NoBandHit.first_gain
#print axioms BitstringSieve.NoBandHit.full_cost
#print axioms BitstringSieve.NoBandHit.single_bounds
#print axioms BitstringSieve.NoBandHit.signed_target
#print axioms BitstringSieve.NoBandHit.single_target

#print axioms BitstringSieve.SingleHit.sizes
#print axioms BitstringSieve.SingleHit.budget
#print axioms BitstringSieve.SingleHit.small_factor
#print axioms BitstringSieve.SingleHit.single_identity
#print axioms BitstringSieve.SingleHit.repeated_identity
#print axioms BitstringSieve.SingleHit.partition
#print axioms BitstringSieve.SingleHit.subtract_first
#print axioms BitstringSieve.SingleHit.reverse_split
#print axioms BitstringSieve.SingleHit.level_range
#print axioms BitstringSieve.SingleHit.ratio
#print axioms BitstringSieve.SingleHit.residual_ranges
#print axioms BitstringSieve.SingleHit.third_hit
#print axioms BitstringSieve.SingleHit.single_bound
#print axioms BitstringSieve.SingleHit.repeated_bounds
#print axioms BitstringSieve.SingleHit.rough_chords
#print axioms BitstringSieve.SingleHit.semiprime_split
#print axioms BitstringSieve.SingleHit.triangle_chord
#print axioms BitstringSieve.SingleHit.triangle_bound
#print axioms BitstringSieve.SingleHit.transfer
#print axioms BitstringSieve.SingleHit.contrast

#print axioms BitstringSieve.ForcedPrime.forced
#print axioms BitstringSieve.ForcedPrime.other_product
#print axioms BitstringSieve.ForcedPrime.unique_prime
#print axioms BitstringSieve.ForcedPrime.two_losses
#print axioms BitstringSieve.ForcedPrime.gain
#print axioms BitstringSieve.ForcedPrime.reduced_length
#print axioms BitstringSieve.ForcedPrime.conductor_factor
#print axioms BitstringSieve.ForcedPrime.expansion
#print axioms BitstringSieve.ForcedPrime.shift_bound
#print axioms BitstringSieve.ForcedPrime.extract
#print axioms BitstringSieve.ForcedPrime.pair_square
#print axioms BitstringSieve.ForcedPrime.minor_exponent
#print axioms BitstringSieve.ForcedPrime.exceptional_count
#print axioms BitstringSieve.ForcedPrime.short_constant
#print axioms BitstringSieve.ForcedPrime.short_kernel
#print axioms BitstringSieve.ForcedPrime.center
#print axioms BitstringSieve.ForcedPrime.transfer

#print axioms BitstringSieve.GaussPair.energy
#print axioms BitstringSieve.GaussPair.phase_energy
#print axioms BitstringSieve.GaussPair.paired_square
#print axioms BitstringSieve.GaussPair.fixed_pair
#print axioms BitstringSieve.GaussPair.small_energy
#print axioms BitstringSieve.GaussPair.large_mass
#print axioms BitstringSieve.GaussPair.weight
#print axioms BitstringSieve.GaussPair.hybrid_range
#print axioms BitstringSieve.GaussPair.full_powers
#print axioms BitstringSieve.GaussPair.one_removed
#print axioms BitstringSieve.GaussPair.two_removed
#print axioms BitstringSieve.GaussPair.left_cubes
#print axioms BitstringSieve.GaussPair.reciprocal_sums
#print axioms BitstringSieve.GaussPair.left_losses
#print axioms BitstringSieve.GaussPair.savings
#print axioms BitstringSieve.GaussPair.large_gain
#print axioms BitstringSieve.GaussPair.complement_exponent

#print axioms BitstringSieve.JointSpectrum.length_exchange
#print axioms BitstringSieve.JointSpectrum.swap
#print axioms BitstringSieve.JointSpectrum.left_shape
#print axioms BitstringSieve.JointSpectrum.center_left
#print axioms BitstringSieve.JointSpectrum.left_count
#print axioms BitstringSieve.JointSpectrum.lower_j_combination
#print axioms BitstringSieve.JointSpectrum.upper_j_combination
#print axioms BitstringSieve.JointSpectrum.lower_j_endpoint
#print axioms BitstringSieve.JointSpectrum.upper_j_endpoint
#print axioms BitstringSieve.JointSpectrum.chord
#print axioms BitstringSieve.JointSpectrum.one_marked
#print axioms BitstringSieve.JointSpectrum.two_marked
#print axioms BitstringSieve.JointSpectrum.common
#print axioms BitstringSieve.JointSpectrum.full_range
#print axioms BitstringSieve.JointSpectrum.center_range
#print axioms BitstringSieve.JointSpectrum.center_small_right
#print axioms BitstringSieve.JointSpectrum.center_right_average
#print axioms BitstringSieve.JointSpectrum.center_right_squares
#print axioms BitstringSieve.JointSpectrum.center_left_unmarked
#print axioms BitstringSieve.JointSpectrum.center_left_marked
#print axioms BitstringSieve.JointSpectrum.center_left_range
#print axioms BitstringSieve.JointSpectrum.center_small_left
#print axioms BitstringSieve.JointSpectrum.phase_cost
#print axioms BitstringSieve.JointSpectrum.complement

#print axioms BitstringSieve.RelativePhase.divisor_swap
#print axioms BitstringSieve.RelativePhase.translate
#print axioms BitstringSieve.RelativePhase.orbit_sum
#print axioms BitstringSieve.RelativePhase.common_restriction
#print axioms BitstringSieve.RelativePhase.relative_eigenvalue
#print axioms BitstringSieve.RelativePhase.multiplier
#print axioms BitstringSieve.RelativePhase.orbit_bound
#print axioms BitstringSieve.RelativePhase.shorter_grid
#print axioms BitstringSieve.RelativePhase.orbit_plancherel
#print axioms BitstringSieve.RelativePhase.combine
#print axioms BitstringSieve.RelativePhase.average_bound
#print axioms BitstringSieve.RelativePhase.mask_zero
#print axioms BitstringSieve.RelativePhase.mask_expansion
#print axioms BitstringSieve.RelativePhase.two_squares
#print axioms BitstringSieve.RelativePhase.only_two_long
#print axioms BitstringSieve.RelativePhase.short_left
#print axioms BitstringSieve.RelativePhase.short_block
#print axioms BitstringSieve.RelativePhase.right_loss
#print axioms BitstringSieve.RelativePhase.small_right
#print axioms BitstringSieve.RelativePhase.left_unmarked
#print axioms BitstringSieve.RelativePhase.left_marked
#print axioms BitstringSieve.RelativePhase.small_left
#print axioms BitstringSieve.RelativePhase.remaining_left

#print axioms BitstringSieve.CrossModuli.principal_left
#print axioms BitstringSieve.CrossModuli.principal_right
#print axioms BitstringSieve.CrossModuli.spacing
#print axioms BitstringSieve.CrossModuli.fourth_to_second
#print axioms BitstringSieve.CrossModuli.paired_lengths
#print axioms BitstringSieve.CrossModuli.common_divisor_loss
#print axioms BitstringSieve.CrossModuli.lift_count
#print axioms BitstringSieve.CrossModuli.small_input_lengths
#print axioms BitstringSieve.CrossModuli.large_input_lengths
#print axioms BitstringSieve.CrossModuli.divisor_center
#print axioms BitstringSieve.CrossModuli.dispersion
#print axioms BitstringSieve.CrossModuli.centering
#print axioms BitstringSieve.CrossModuli.switch_inverse
#print axioms BitstringSieve.CrossModuli.switch_phase
#print axioms BitstringSieve.CrossModuli.diagonal_scale
#print axioms BitstringSieve.CrossModuli.frequency_product
#print axioms BitstringSieve.CrossModuli.dispersion_margin
#print axioms BitstringSieve.CrossModuli.frequency_size
#print axioms BitstringSieve.CrossModuli.right_split
#print axioms BitstringSieve.CrossModuli.endpoint_cells
#print axioms BitstringSieve.CrossModuli.left_split
#print axioms BitstringSieve.CrossModuli.variance_permutation
#print axioms BitstringSieve.CrossModuli.switch_coprime
#print axioms BitstringSieve.CrossModuli.boundary_saving
#print axioms BitstringSieve.CrossModuli.final_split

#print axioms BitstringSieve.PrincipalMultiples.ram_divisors
#print axioms BitstringSieve.PrincipalMultiples.divisor_formula
#print axioms BitstringSieve.PrincipalMultiples.rough_product
#print axioms BitstringSieve.PrincipalMultiples.same_gcd
#print axioms BitstringSieve.PrincipalMultiples.remaining_prime
#print axioms BitstringSieve.PrincipalMultiples.ram_multiple
#print axioms BitstringSieve.PrincipalMultiples.response_multiple
#print axioms BitstringSieve.PrincipalMultiples.multiple_weight
#print axioms BitstringSieve.PrincipalMultiples.kernel
#print axioms BitstringSieve.PrincipalMultiples.group_lengths
#print axioms BitstringSieve.PrincipalMultiples.triple_range
#print axioms BitstringSieve.PrincipalMultiples.concrete_range
#print axioms BitstringSieve.PrincipalMultiples.multiple_bound
#print axioms BitstringSieve.PrincipalMultiples.centered_shift
#print axioms BitstringSieve.PrincipalMultiples.principal_bound

#print axioms BitstringSieve.ThreePairings.matchings
#print axioms BitstringSieve.ThreePairings.centered_difference
#print axioms BitstringSieve.ThreePairings.free_prime
#print axioms BitstringSieve.ThreePairings.levels
#print axioms BitstringSieve.ThreePairings.exceptional_mass
#print axioms BitstringSieve.ThreePairings.fractional_cover
#print axioms BitstringSieve.ThreePairings.overlap
#print axioms BitstringSieve.ThreePairings.majority
#print axioms BitstringSieve.ThreePairings.three_costs
#print axioms BitstringSieve.ThreePairings.constants
#print axioms BitstringSieve.ThreePairings.hidden_pair
#print axioms BitstringSieve.ThreePairings.separation
#print axioms BitstringSieve.ThreePairings.crossing
#print axioms BitstringSieve.ThreePairings.double_crossing
#print axioms BitstringSieve.ThreePairings.outer_positions
#print axioms BitstringSieve.ThreePairings.three_too_large
#print axioms BitstringSieve.ThreePairings.ratio_sum
#print axioms BitstringSieve.ThreePairings.ratio_product
#print axioms BitstringSieve.ThreePairings.model_weights
#print axioms BitstringSieve.ThreePairings.equal_tests
#print axioms BitstringSieve.ThreePairings.on_target
#print axioms BitstringSieve.ThreePairings.common_prime
#print axioms BitstringSieve.ThreePairings.collision_bound

#print axioms BitstringSieve.AnchoredCompletions.one_class
#print axioms BitstringSieve.AnchoredCompletions.residual_step
#print axioms BitstringSieve.AnchoredCompletions.residual_coprime
#print axioms BitstringSieve.AnchoredCompletions.small_determinant
#print axioms BitstringSieve.AnchoredCompletions.eliminate
#print axioms BitstringSieve.AnchoredCompletions.nonzero_eliminant
#print axioms BitstringSieve.AnchoredCompletions.saving
#print axioms BitstringSieve.AnchoredCompletions.root_separation
#print axioms BitstringSieve.AnchoredCompletions.simultaneous_core
#print axioms BitstringSieve.AnchoredCompletions.singleton_cost
#print axioms BitstringSieve.AnchoredCompletions.deletion_budget
#print axioms BitstringSieve.AnchoredCompletions.common_windows
#print axioms BitstringSieve.AnchoredCompletions.off_diagonal
#print axioms BitstringSieve.AnchoredCompletions.window_bound
#print axioms BitstringSieve.AnchoredCompletions.short_threshold
#print axioms BitstringSieve.AnchoredCompletions.long_threshold

#print axioms BitstringSieve.ShortDeterminants.admissible_three
#print axioms BitstringSieve.ShortDeterminants.gap_at_three
#print axioms BitstringSieve.ShortDeterminants.disjoint_tests
#print axioms BitstringSieve.ShortDeterminants.coincident_roots
#print axioms BitstringSieve.ShortDeterminants.local_same
#print axioms BitstringSieve.ShortDeterminants.local_different
#print axioms BitstringSieve.ShortDeterminants.local_average
#print axioms BitstringSieve.ShortDeterminants.local_loss
#print axioms BitstringSieve.ShortDeterminants.triangular_multiples
#print axioms BitstringSieve.ShortDeterminants.transfer_variance
#print axioms BitstringSieve.ShortDeterminants.variance_expansion
#print axioms BitstringSieve.ShortDeterminants.mixed_windows
#print axioms BitstringSieve.ShortDeterminants.mixed_diagonal
#print axioms BitstringSieve.ShortDeterminants.swap_pairs
#print axioms BitstringSieve.ShortDeterminants.subtract_comparison
#print axioms BitstringSieve.ShortDeterminants.centered_threshold

#print axioms BitstringSieve.CongruenceErrors.labelled_determinant
#print axioms BitstringSieve.CongruenceErrors.recover_quotient
#print axioms BitstringSieve.CongruenceErrors.inverse_condition
#print axioms BitstringSieve.CongruenceErrors.coprime_indices
#print axioms BitstringSieve.CongruenceErrors.inverse_class
#print axioms BitstringSieve.CongruenceErrors.separate_phase
#print axioms BitstringSieve.CongruenceErrors.phase_converse
#print axioms BitstringSieve.CongruenceErrors.phase_frequency
#print axioms BitstringSieve.CongruenceErrors.uniform_residues
#print axioms BitstringSieve.CongruenceErrors.error_exponent
#print axioms BitstringSieve.CongruenceErrors.residue_loss
#print axioms BitstringSieve.CongruenceErrors.product_range
#print axioms BitstringSieve.CongruenceErrors.sieve_budget
#print axioms BitstringSieve.CongruenceErrors.examples
#print axioms BitstringSieve.CongruenceErrors.full_range_cost
#print axioms BitstringSieve.CongruenceErrors.center_at_one
#print axioms BitstringSieve.CongruenceErrors.excluded_mass
#print axioms BitstringSieve.CongruenceErrors.restore_mean

#print axioms BitstringSieve.ThreePrimeIndices.inverse_reciprocity
#print axioms BitstringSieve.ThreePrimeIndices.shift_phase
#print axioms BitstringSieve.ThreePrimeIndices.inverse_restriction
#print axioms BitstringSieve.ThreePrimeIndices.phase_difference
#print axioms BitstringSieve.ThreePrimeIndices.level_recovery
#print axioms BitstringSieve.ThreePrimeIndices.collision
#print axioms BitstringSieve.ThreePrimeIndices.difference_fibre
#print axioms BitstringSieve.ThreePrimeIndices.grouped_norm
#print axioms BitstringSieve.ThreePrimeIndices.level_norm_budget
#print axioms BitstringSieve.ThreePrimeIndices.Scales.sizes
#print axioms BitstringSieve.ThreePrimeIndices.Scales.dual_loss
#print axioms BitstringSieve.ThreePrimeIndices.Scales.exceptional_loss
#print axioms BitstringSieve.ThreePrimeIndices.Scales.spectral
#print axioms BitstringSieve.ThreePrimeIndices.Scales.ramanujan
#print axioms BitstringSieve.ThreePrimeIndices.Scales.multiple_sizes
#print axioms BitstringSieve.ThreePrimeIndices.Scales.multiple_cost
#print axioms BitstringSieve.ThreePrimeIndices.Scales.diagonal_frequency
#print axioms BitstringSieve.ThreePrimeIndices.Scales.diagonal_product
#print axioms BitstringSieve.ThreePrimeIndices.Scales.local_product
#print axioms BitstringSieve.ThreePrimeIndices.covered_labels
#print axioms BitstringSieve.ThreePrimeIndices.remaining_diagonal

#print axioms BitstringSieve.JointFactors.colour_count
#print axioms BitstringSieve.JointFactors.colour_weight
#print axioms BitstringSieve.JointFactors.common_inverse
#print axioms BitstringSieve.JointFactors.joint_phase
#print axioms BitstringSieve.JointFactors.difference_fibre
#print axioms BitstringSieve.JointFactors.ratio_count
#print axioms BitstringSieve.JointFactors.first_crossing
#print axioms BitstringSieve.JointFactors.truncated_inverse
#print axioms BitstringSieve.JointFactors.regrouping
#print axioms BitstringSieve.JointFactors.frequency_fits
#print axioms BitstringSieve.JointFactors.dual_fits
#print axioms BitstringSieve.JointFactors.repeated_pairs
#print axioms BitstringSieve.JointFactors.ramanujan_cost
#print axioms BitstringSieve.JointFactors.spectral_cost
#print axioms BitstringSieve.JointFactors.sparse_cost
#print axioms BitstringSieve.JointFactors.both_sides_needed
#print axioms BitstringSieve.JointFactors.original_gap
#print axioms BitstringSieve.JointFactors.short_tail
#print axioms BitstringSieve.JointFactors.six_groups
#print axioms BitstringSieve.JointFactors.local_repeated
#print axioms BitstringSieve.JointFactors.local_six_groups

#print axioms BitstringSieve.DualWindows.completion
#print axioms BitstringSieve.DualWindows.gram
#print axioms BitstringSieve.DualWindows.energy
#print axioms BitstringSieve.DualWindows.tensor_gram
#print axioms BitstringSieve.DualWindows.split_axes
#print axioms BitstringSieve.DualWindows.cross_products
#print axioms BitstringSieve.DualWindows.weighted_repetitions
#print axioms BitstringSieve.DualWindows.rectangle_scale
#print axioms BitstringSieve.DualWindows.weighted_diagonal
#print axioms BitstringSieve.DualWindows.diagonal_budget
#print axioms BitstringSieve.DualWindows.zero_dual
#print axioms BitstringSieve.DualWindows.spectral_terms
#print axioms BitstringSieve.DualWindows.spectral_budget
#print axioms BitstringSieve.DualWindows.exceptional_count
#print axioms BitstringSieve.DualWindows.exceptional_area
#print axioms BitstringSieve.DualWindows.mean_gain
#print axioms BitstringSieve.DualWindows.twist_ranges

#print axioms BitstringSieve.ConductorBands.lift_sum
#print axioms BitstringSieve.ConductorBands.two_gauss
#print axioms BitstringSieve.ConductorBands.unit_phase
#print axioms BitstringSieve.ConductorBands.recombine
#print axioms BitstringSieve.ConductorBands.mask_energy
#print axioms BitstringSieve.ConductorBands.quotient_product
#print axioms BitstringSieve.ConductorBands.convolution_norm
#print axioms BitstringSieve.ConductorBands.sparse_energy
#print axioms BitstringSieve.ConductorBands.critical_point
#print axioms BitstringSieve.ConductorBands.inverse_taylor
#print axioms BitstringSieve.ConductorBands.hessian
#print axioms BitstringSieve.ConductorBands.lift_repetition
#print axioms BitstringSieve.ConductorBands.lift_target
#print axioms BitstringSieve.ConductorBands.lift_zero
#print axioms BitstringSieve.ConductorBands.lift_spectral
#print axioms BitstringSieve.ConductorBands.large_gap
#print axioms BitstringSieve.ConductorBands.sieve_length
#print axioms BitstringSieve.ConductorBands.sieve_normalization
#print axioms BitstringSieve.ConductorBands.sparse_budget
#print axioms BitstringSieve.ConductorBands.per_modulus
#print axioms BitstringSieve.ConductorBands.corner

#print axioms BitstringSieve.PhasePairing.cancel_phases
#print axioms BitstringSieve.PhasePairing.all_shifts
#print axioms BitstringSieve.PhasePairing.center
#print axioms BitstringSieve.PhasePairing.shift_energy
#print axioms BitstringSieve.PhasePairing.outer_square
#print axioms BitstringSieve.PhasePairing.two_lifts
#print axioms BitstringSieve.PhasePairing.shared_inverse
#print axioms BitstringSieve.PhasePairing.harmonic_norm
#print axioms BitstringSieve.PhasePairing.restored_scale
#print axioms BitstringSieve.PhasePairing.repeated_scale
#print axioms BitstringSieve.PhasePairing.repeated_target
#print axioms BitstringSieve.PhasePairing.zero_target
#print axioms BitstringSieve.PhasePairing.spectral_scale
#print axioms BitstringSieve.PhasePairing.spectral_budget
#print axioms BitstringSieve.PhasePairing.long_index
#print axioms BitstringSieve.PhasePairing.inverse_interval
#print axioms BitstringSieve.PhasePairing.smooth_budget
#print axioms BitstringSieve.PhasePairing.harmonic_budget
#print axioms BitstringSieve.PhasePairing.high_corner

#print axioms BitstringSieve.DirichletBounds.residue_variance
#print axioms BitstringSieve.DirichletBounds.translated_box
#print axioms BitstringSieve.DirichletBounds.average_anchor
#print axioms BitstringSieve.DirichletBounds.replace_factor
#print axioms BitstringSieve.DirichletBounds.exceptional_count
#print axioms BitstringSieve.DirichletBounds.flat_input
#print axioms BitstringSieve.DirichletBounds.selected_square
#print axioms BitstringSieve.DirichletBounds.small_twist
#print axioms BitstringSieve.DirichletBounds.coordinate_exponent
#print axioms BitstringSieve.DirichletBounds.weighted_target
#print axioms BitstringSieve.DirichletBounds.uniform_selection
#print axioms BitstringSieve.DirichletBounds.upper_corner
#print axioms BitstringSieve.DirichletBounds.per_modulus

#print axioms BitstringSieve.NeighborCorrelations.short_product
#print axioms BitstringSieve.NeighborCorrelations.lag_inversion
#print axioms BitstringSieve.NeighborCorrelations.spectrum_energy
#print axioms BitstringSieve.NeighborCorrelations.middle_lags
#print axioms BitstringSieve.NeighborCorrelations.sparse_coupling
#print axioms BitstringSieve.NeighborCorrelations.isolated_lag
#print axioms BitstringSieve.NeighborCorrelations.symmetric_change
#print axioms BitstringSieve.NeighborCorrelations.changes
#print axioms BitstringSieve.NeighborCorrelations.exceptional_lags
#print axioms BitstringSieve.NeighborCorrelations.odd_completion
#print axioms BitstringSieve.NeighborCorrelations.odd_excludes
#print axioms BitstringSieve.NeighborCorrelations.mean_square_budget
#print axioms BitstringSieve.NeighborCorrelations.mean_square_saving
#print axioms BitstringSieve.NeighborCorrelations.pair_budget

#print axioms BitstringSieve.RoughChanges.no_shared_divisor
#print axioms BitstringSieve.RoughChanges.opposite_divisor
#print axioms BitstringSieve.RoughChanges.product_cutoff
#print axioms BitstringSieve.RoughChanges.negative_crossing
#print axioms BitstringSieve.RoughChanges.centered_crossing
#print axioms BitstringSieve.RoughChanges.class_mass
#print axioms BitstringSieve.RoughChanges.class_energy
#print axioms BitstringSieve.RoughChanges.paired_error
#print axioms BitstringSieve.RoughChanges.sieve_transfer
#print axioms BitstringSieve.RoughChanges.sixth_root
#print axioms BitstringSieve.RoughChanges.fifth_root
#print axioms BitstringSieve.RoughChanges.model_sixth
#print axioms BitstringSieve.RoughChanges.model_fifth
#print axioms BitstringSieve.RoughChanges.marked_bound
#print axioms BitstringSieve.RoughChanges.simultaneous_tests
#print axioms BitstringSieve.RoughChanges.positive_of_crossing
#print axioms BitstringSieve.RoughChanges.margins
#print axioms BitstringSieve.RoughChanges.subset_variance
#print axioms BitstringSieve.RoughChanges.variance_margin
#print axioms BitstringSieve.RoughChanges.variance_pairs

#print axioms BitstringSieve.JointCounts.first_hit
#print axioms BitstringSieve.JointCounts.residual_range
#print axioms BitstringSieve.JointCounts.prefix_level
#print axioms BitstringSieve.JointCounts.kernel
#print axioms BitstringSieve.JointCounts.short_factor
#print axioms BitstringSieve.JointCounts.joint_upper
#print axioms BitstringSieve.JointCounts.weighted_lower
#print axioms BitstringSieve.JointCounts.sixth_root_gain
#print axioms BitstringSieve.JointCounts.half_weight
#print axioms BitstringSieve.JointCounts.quarter_weight
#print axioms BitstringSieve.JointCounts.semiprime_only
#print axioms BitstringSieve.JointCounts.joint_interval
#print axioms BitstringSieve.JointCounts.improves_target
#print axioms BitstringSieve.JointCounts.positive_of_slack
#print axioms BitstringSieve.JointCounts.intensity
#print axioms BitstringSieve.JointCounts.split_sign
#print axioms BitstringSieve.JointCounts.parity_contrast
#print axioms BitstringSieve.JointCounts.mixed_obstruction
#print axioms BitstringSieve.JointCounts.even_obstruction

#print axioms BitstringSieve.MobiusTail.marked_zero
#print axioms BitstringSieve.MobiusTail.double_zero
#print axioms BitstringSieve.MobiusTail.add_marks
#print axioms BitstringSieve.MobiusTail.remove_primes
#print axioms BitstringSieve.MobiusTail.band_change
#print axioms BitstringSieve.MobiusTail.band_bound
#print axioms BitstringSieve.MobiusTail.crossing_cost
#print axioms BitstringSieve.MobiusTail.integer_crossing
#print axioms BitstringSieve.MobiusTail.two_jumps
#print axioms BitstringSieve.MobiusTail.close_pair
#print axioms BitstringSieve.MobiusTail.band_square
#print axioms BitstringSieve.MobiusTail.sparse_exponents
#print axioms BitstringSieve.MobiusTail.retain_signed
#print axioms BitstringSieve.MobiusTail.ramp_start
#print axioms BitstringSieve.MobiusTail.ramp_stop
#print axioms BitstringSieve.MobiusTail.ramp_slope_cost
#print axioms BitstringSieve.MobiusTail.ramp_energy
#print axioms BitstringSieve.MobiusTail.ramp_nonneg
#print axioms BitstringSieve.MobiusTail.two_small
#print axioms BitstringSieve.MobiusTail.band_error
#print axioms BitstringSieve.MobiusTail.rough_transfer

#print axioms BitstringSieve.ActivePairs.charge_bounds
#print axioms BitstringSieve.ActivePairs.ramp_cap
#print axioms BitstringSieve.ActivePairs.charge_support
#print axioms BitstringSieve.ActivePairs.two_active
#print axioms BitstringSieve.ActivePairs.affine_charge
#print axioms BitstringSieve.ActivePairs.ramp_drop
#print axioms BitstringSieve.ActivePairs.loss_le
#print axioms BitstringSieve.ActivePairs.three_active
#print axioms BitstringSieve.ActivePairs.initial_level
#print axioms BitstringSieve.ActivePairs.ordered_pairs
#print axioms BitstringSieve.ActivePairs.extra_primes
#print axioms BitstringSieve.ActivePairs.two_factor_example
#print axioms BitstringSieve.ActivePairs.exchange
#print axioms BitstringSieve.ActivePairs.moment_cost
#print axioms BitstringSieve.ActivePairs.sufficient
#print axioms BitstringSieve.ActivePairs.four_small
#print axioms BitstringSieve.ActivePairs.parameters
#print axioms BitstringSieve.ActivePairs.place_three
#print axioms BitstringSieve.ActivePairs.grouped_level
#print axioms BitstringSieve.ActivePairs.update_below
#print axioms BitstringSieve.ActivePairs.update_same
#print axioms BitstringSieve.ActivePairs.no_positive
#print axioms BitstringSieve.ActivePairs.new_upper

#print axioms BitstringSieve.AdaptiveBudget.fee_bounds
#print axioms BitstringSieve.AdaptiveBudget.fee_support
#print axioms BitstringSieve.AdaptiveBudget.ramp_antitone
#print axioms BitstringSieve.AdaptiveBudget.ramp_last
#print axioms BitstringSieve.AdaptiveBudget.second_pays
#print axioms BitstringSieve.AdaptiveBudget.inside_knot
#print axioms BitstringSieve.AdaptiveBudget.loss_cap
#print axioms BitstringSieve.AdaptiveBudget.two_below
#print axioms BitstringSieve.AdaptiveBudget.one_below
#print axioms BitstringSieve.AdaptiveBudget.four_covered
#print axioms BitstringSieve.AdaptiveBudget.capacities
#print axioms BitstringSieve.AdaptiveBudget.placement_limit
#print axioms BitstringSieve.AdaptiveBudget.group_count
#print axioms BitstringSieve.AdaptiveBudget.terminal_inherited
#print axioms BitstringSieve.AdaptiveBudget.no_recharge
#print axioms BitstringSieve.AdaptiveBudget.direct_charge
#print axioms BitstringSieve.AdaptiveBudget.payment_size
#print axioms BitstringSieve.AdaptiveBudget.payment_error
#print axioms BitstringSieve.AdaptiveBudget.total_error
#print axioms BitstringSieve.AdaptiveBudget.adaptive_difference
#print axioms BitstringSieve.AdaptiveBudget.high_count_change
#print axioms BitstringSieve.AdaptiveBudget.bounded_window
#print axioms BitstringSieve.AdaptiveBudget.sufficient
#print axioms BitstringSieve.AdaptiveBudget.wider_parameters
#print axioms BitstringSieve.AdaptiveBudget.upper_bound

#print axioms BitstringSieve.OverlappingProducts.pair_bounds
#print axioms BitstringSieve.OverlappingProducts.pair_support
#print axioms BitstringSieve.OverlappingProducts.diff_size
#print axioms BitstringSieve.OverlappingProducts.cost_bounds
#print axioms BitstringSieve.OverlappingProducts.linear_zero
#print axioms BitstringSieve.OverlappingProducts.convex_end
#print axioms BitstringSieve.OverlappingProducts.short_mark
#print axioms BitstringSieve.OverlappingProducts.single_slot
#print axioms BitstringSieve.OverlappingProducts.expand_two
#print axioms BitstringSieve.OverlappingProducts.anchored_bound
#print axioms BitstringSieve.OverlappingProducts.five_one_small
#print axioms BitstringSieve.OverlappingProducts.collision
#print axioms BitstringSieve.OverlappingProducts.five_fit
#print axioms BitstringSieve.OverlappingProducts.repeated_bounds
#print axioms BitstringSieve.OverlappingProducts.repeated_share
#print axioms BitstringSieve.OverlappingProducts.residual_space
#print axioms BitstringSieve.OverlappingProducts.overlap_cost
#print axioms BitstringSieve.OverlappingProducts.nonpositive_without_payment
#print axioms BitstringSieve.OverlappingProducts.collision_absolute
#print axioms BitstringSieve.OverlappingProducts.cost_error
#print axioms BitstringSieve.OverlappingProducts.enough_slack
#print axioms BitstringSieve.OverlappingProducts.slack_lower
#print axioms BitstringSieve.OverlappingProducts.parity_bracket
#print axioms BitstringSieve.OverlappingProducts.parity_gap
#print axioms BitstringSieve.OverlappingProducts.third_parameters
#print axioms BitstringSieve.OverlappingProducts.third_placement
#print axioms BitstringSieve.OverlappingProducts.lower_argument
#print axioms BitstringSieve.OverlappingProducts.third_upper

#print axioms BitstringSieve.SameParity.wrong_sign
#print axioms BitstringSieve.SameParity.complement_bound
#print axioms BitstringSieve.SameParity.lengths
#print axioms BitstringSieve.SameParity.no_all_marked
#print axioms BitstringSieve.SameParity.odd_length
#print axioms BitstringSieve.SameParity.even_length
#print axioms BitstringSieve.SameParity.negative_mark
#print axioms BitstringSieve.SameParity.positive_start
#print axioms BitstringSieve.SameParity.two_signs
#print axioms BitstringSieve.SameParity.orbit_bound
#print axioms BitstringSieve.SameParity.jacobi_bound
#print axioms BitstringSieve.SameParity.common_energy
#print axioms BitstringSieve.SameParity.common_scale
#print axioms BitstringSieve.SameParity.conductor_expansion
#print axioms BitstringSieve.SameParity.mark_range
#print axioms BitstringSieve.SameParity.residual_even
#print axioms BitstringSieve.SameParity.residual_odd
#print axioms BitstringSieve.SameParity.prime_majorant
#print axioms BitstringSieve.SameParity.prime_power_sum
#print axioms BitstringSieve.SameParity.local_survival
#print axioms BitstringSieve.SameParity.local_density
#print axioms BitstringSieve.SameParity.triples_bound
#print axioms BitstringSieve.SameParity.semiprimes_bound
#print axioms BitstringSieve.SameParity.small_split_mass
#print axioms BitstringSieve.SameParity.conditional_sum
#print axioms BitstringSieve.SameParity.mixed_upper
#print axioms BitstringSieve.SameParity.necessary
#print axioms BitstringSieve.SameParity.oriented
#print axioms BitstringSieve.SameParity.shifted_pressure

#print axioms BitstringSieve.OddNeighbors.upper_reserve
#print axioms BitstringSieve.OddNeighbors.cofactor_sign
#print axioms BitstringSieve.OddNeighbors.proportion
#print axioms BitstringSieve.OddNeighbors.vanishing
#print axioms BitstringSieve.OddNeighbors.remove_slot
#print axioms BitstringSieve.OddNeighbors.small_slot
#print axioms BitstringSieve.OddNeighbors.single
#print axioms BitstringSieve.OddNeighbors.unmarked
#print axioms BitstringSieve.OddNeighbors.first_square
#print axioms BitstringSieve.OddNeighbors.narrow_cube
#print axioms BitstringSieve.OddNeighbors.one_mark
#print axioms BitstringSieve.OddNeighbors.two_marks
#print axioms BitstringSieve.OddNeighbors.full_range
#print axioms BitstringSieve.OddNeighbors.narrow_range
#print axioms BitstringSieve.OddNeighbors.inner_ranges
#print axioms BitstringSieve.OddNeighbors.medium
#print axioms BitstringSieve.OddNeighbors.disjoint_arcs
#print axioms BitstringSieve.OddNeighbors.local_survival
#print axioms BitstringSieve.OddNeighbors.event_surplus
#print axioms BitstringSieve.OddNeighbors.pair_surplus
#print axioms BitstringSieve.OddNeighbors.support_mass
#print axioms BitstringSieve.OddNeighbors.second_moment
#print axioms BitstringSieve.OddNeighbors.good_gap
#print axioms BitstringSieve.OddNeighbors.relative_size

#print axioms BitstringSieve.OddPhases.complementary
#print axioms BitstringSieve.OddPhases.required_energy
#print axioms BitstringSieve.OddPhases.zero_slot
#print axioms BitstringSieve.OddPhases.weighted_powers
#print axioms BitstringSieve.OddPhases.cost_growth
#print axioms BitstringSieve.OddPhases.right_conductor
#print axioms BitstringSieve.OddPhases.single_mark_only
#print axioms BitstringSieve.OddPhases.large_mark
#print axioms BitstringSieve.OddPhases.marked_pair
#print axioms BitstringSieve.OddPhases.exclude_right_mark
#print axioms BitstringSieve.OddPhases.left_mark
#print axioms BitstringSieve.OddPhases.left_free
#print axioms BitstringSieve.OddPhases.local_square
#print axioms BitstringSieve.OddPhases.local_mark
#print axioms BitstringSieve.OddPhases.triple_local
#print axioms BitstringSieve.OddPhases.mixed_endpoint
#print axioms BitstringSieve.OddPhases.progression
#print axioms BitstringSieve.OddPhases.mixed_lengths
#print axioms BitstringSieve.OddPhases.twist_square
#print axioms BitstringSieve.OddPhases.twist_bound
#print axioms BitstringSieve.OddPhases.product_index
#print axioms BitstringSieve.OddPhases.target
#print axioms BitstringSieve.OddPhases.second_target

#print axioms BitstringSieve.CorrelationFlow.cofactor_count
#print axioms BitstringSieve.CorrelationFlow.turn_residue
#print axioms BitstringSieve.CorrelationFlow.turn_period
#print axioms BitstringSieve.CorrelationFlow.turn_card
#print axioms BitstringSieve.CorrelationFlow.turn_candidate
#print axioms BitstringSieve.CorrelationFlow.delay
#print axioms BitstringSieve.CorrelationFlow.one_hit
#print axioms BitstringSieve.CorrelationFlow.count_step
#print axioms BitstringSieve.CorrelationFlow.hit_class
#print axioms BitstringSieve.CorrelationFlow.hit_error
#print axioms BitstringSieve.CorrelationFlow.hit_bound
#print axioms BitstringSieve.CorrelationFlow.model_pos
#print axioms BitstringSieve.CorrelationFlow.model_mul
#print axioms BitstringSieve.CorrelationFlow.correlation_eq_bias
#print axioms BitstringSieve.CorrelationFlow.drop_nonneg
#print axioms BitstringSieve.CorrelationFlow.split
#print axioms BitstringSieve.CorrelationFlow.evolution
#print axioms BitstringSieve.CorrelationFlow.delayed_evolution
#print axioms BitstringSieve.CorrelationFlow.mixture
#print axioms BitstringSieve.CorrelationFlow.signed_sum
#print axioms BitstringSieve.CorrelationFlow.relative_sum
#print axioms BitstringSieve.CorrelationFlow.derivative
#print axioms BitstringSieve.CorrelationFlow.buchstab_weight
#print axioms BitstringSieve.CorrelationFlow.profile_equation
#print axioms BitstringSieve.CorrelationFlow.final_lower
#print axioms BitstringSieve.CorrelationFlow.delayed_derivative
#print axioms BitstringSieve.CorrelationFlow.different_steps

#print axioms BitstringSieve.InverseProjection.local_mean
#print axioms BitstringSieve.InverseProjection.local_factor
#print axioms BitstringSieve.InverseProjection.expansion
#print axioms BitstringSieve.InverseProjection.omitted
#print axioms BitstringSieve.InverseProjection.support
#print axioms BitstringSieve.InverseProjection.nonprincipal
#print axioms BitstringSieve.InverseProjection.two_active
#print axioms BitstringSieve.InverseProjection.positive_pair
#print axioms BitstringSieve.InverseProjection.decimal_gap

#print axioms BitstringSieve.LargestPrime.sum_smaller
#print axioms BitstringSieve.LargestPrime.local_discrepancy
#print axioms BitstringSieve.LargestPrime.ordered_loss
#print axioms BitstringSieve.LargestPrime.sieve_expansion
#print axioms BitstringSieve.LargestPrime.remove_means
#print axioms BitstringSieve.LargestPrime.pair_identity
#print axioms BitstringSieve.LargestPrime.weighted_count
#print axioms BitstringSieve.LargestPrime.two_cuts
#print axioms BitstringSieve.LargestPrime.weighted_bounds
#print axioms BitstringSieve.LargestPrime.sufficient

#print axioms BitstringSieve.SimultaneousFactors.least_factor
#print axioms BitstringSieve.SimultaneousFactors.distinct
#print axioms BitstringSieve.SimultaneousFactors.later
#print axioms BitstringSieve.SimultaneousFactors.shift
#print axioms BitstringSieve.SimultaneousFactors.restricted
#print axioms BitstringSieve.SimultaneousFactors.credits
#print axioms BitstringSieve.SimultaneousFactors.pivot
#print axioms BitstringSieve.SimultaneousFactors.comparison
#print axioms BitstringSieve.SimultaneousFactors.sufficient

#print axioms BitstringSieve.FifthRoot.product_bound
#print axioms BitstringSieve.FifthRoot.four_factors
#print axioms BitstringSieve.FifthRoot.heavy_payment
#print axioms BitstringSieve.FifthRoot.marginal
#print axioms BitstringSieve.FifthRoot.short_pairs
#print axioms BitstringSieve.FifthRoot.counts
#print axioms BitstringSieve.FifthRoot.comparison
#print axioms BitstringSieve.FifthRoot.short_test
#print axioms BitstringSieve.FifthRoot.diagnostic

#print axioms BitstringSieve.SemiprimePairing.even_lengths
#print axioms BitstringSieve.SemiprimePairing.wrong_sign
#print axioms BitstringSieve.SemiprimePairing.reverse_charge
#print axioms BitstringSieve.SemiprimePairing.block_bound
#print axioms BitstringSieve.SemiprimePairing.decomposition
#print axioms BitstringSieve.SemiprimePairing.allowance
#print axioms BitstringSieve.SemiprimePairing.comparison
#print axioms BitstringSieve.SemiprimePairing.level_test
#print axioms BitstringSieve.SemiprimePairing.swap

#print axioms BitstringSieve.CofactorOverlap.mark_count
#print axioms BitstringSieve.CofactorOverlap.least_after_mark
#print axioms BitstringSieve.CofactorOverlap.net
#print axioms BitstringSieve.CofactorOverlap.sharing
#print axioms BitstringSieve.CofactorOverlap.cancelled
#print axioms BitstringSieve.CofactorOverlap.regroup
#print axioms BitstringSieve.CofactorOverlap.upper
#print axioms BitstringSieve.CofactorOverlap.test

#print axioms BitstringSieve.PrimeTriple.triple_marks
#print axioms BitstringSieve.PrimeTriple.four_marks
#print axioms BitstringSieve.PrimeTriple.extra_nonneg
#print axioms BitstringSieve.PrimeTriple.reversal
#print axioms BitstringSieve.PrimeTriple.sum_reversal
#print axioms BitstringSieve.PrimeTriple.regroup
#print axioms BitstringSieve.PrimeTriple.mixed_lower
#print axioms BitstringSieve.PrimeTriple.correction
#print axioms BitstringSieve.PrimeTriple.upper
#print axioms BitstringSieve.PrimeTriple.transfer
#print axioms BitstringSieve.PrimeTriple.single_charge
#print axioms BitstringSieve.PrimeTriple.adjusted
#print axioms BitstringSieve.PrimeTriple.adjusted_transfer

#print axioms BitstringSieve.LargeDivisor.split_square
#print axioms BitstringSieve.LargeDivisor.prime_zero
#print axioms BitstringSieve.LargeDivisor.two_slots
#print axioms BitstringSieve.LargeDivisor.long_zero
#print axioms BitstringSieve.LargeDivisor.weight_cap
#print axioms BitstringSieve.LargeDivisor.cost
#print axioms BitstringSieve.LargeDivisor.corners
#print axioms BitstringSieve.LargeDivisor.decomposition
#print axioms BitstringSieve.LargeDivisor.signed_lower
#print axioms BitstringSieve.LargeDivisor.signed_test
#print axioms BitstringSieve.LargeDivisor.parity_identity
#print axioms BitstringSieve.LargeDivisor.parity_lower
#print axioms BitstringSieve.LargeDivisor.sign_lower

#print axioms BitstringSieve.BalancedTransfer.inversion
#print axioms BitstringSieve.BalancedTransfer.short_divisors
#print axioms BitstringSieve.BalancedTransfer.large_prime
#print axioms BitstringSieve.BalancedTransfer.tail_zero
#print axioms BitstringSieve.BalancedTransfer.complete
#print axioms BitstringSieve.BalancedTransfer.boundary
#print axioms BitstringSieve.BalancedTransfer.weighted
#print axioms BitstringSieve.BalancedTransfer.transfer
#print axioms BitstringSieve.BalancedTransfer.comparison
#print axioms BitstringSieve.BalancedTransfer.test

#print axioms BitstringSieve.ShortPairs.ordered_pairs
#print axioms BitstringSieve.ShortPairs.triple_pairs
#print axioms BitstringSieve.ShortPairs.star
#print axioms BitstringSieve.ShortPairs.triangle
#print axioms BitstringSieve.ShortPairs.triple_gap
#print axioms BitstringSieve.ShortPairs.triple_bounds
#print axioms BitstringSieve.ShortPairs.star_gap
#print axioms BitstringSieve.ShortPairs.triangle_gap
#print axioms BitstringSieve.ShortPairs.four_bounds
#print axioms BitstringSieve.ShortPairs.triangle_lower
#print axioms BitstringSieve.ShortPairs.four_slope
#print axioms BitstringSieve.ShortPairs.sharp
#print axioms BitstringSieve.ShortPairs.separation
#print axioms BitstringSieve.ShortPairs.signed
#print axioms BitstringSieve.ShortPairs.regroup
#print axioms BitstringSieve.ShortPairs.test
#print axioms BitstringSieve.ShortPairs.collapse
#print axioms BitstringSieve.ShortPairs.collapse_three
#print axioms BitstringSieve.ShortPairs.collapse_four
#print axioms BitstringSieve.ShortPairs.signed_loss
#print axioms BitstringSieve.ShortPairs.grouped_test

#print axioms BitstringSieve.LongCofactor.long_range
#print axioms BitstringSieve.LongCofactor.quotient_large
#print axioms BitstringSieve.LongCofactor.split_indicator
#print axioms BitstringSieve.LongCofactor.separate
#print axioms BitstringSieve.LongCofactor.prime_center
#print axioms BitstringSieve.LongCofactor.triple_residual
#print axioms BitstringSieve.LongCofactor.triple_range
#print axioms BitstringSieve.LongCofactor.calibrate
#print axioms BitstringSieve.LongCofactor.at_h
#print axioms BitstringSieve.LongCofactor.common_h_sum
#print axioms BitstringSieve.LongCofactor.sieve_error
#print axioms BitstringSieve.LongCofactor.comparison
#print axioms BitstringSieve.LongCofactor.test

#print axioms BitstringSieve.LeastQuotient.strip
#print axioms BitstringSieve.LeastQuotient.identify
#print axioms BitstringSieve.LeastQuotient.same_pair
#print axioms BitstringSieve.LeastQuotient.band
#print axioms BitstringSieve.LeastQuotient.negative_cut
#print axioms BitstringSieve.LeastQuotient.small_excess
#print axioms BitstringSieve.LeastQuotient.second_slot
#print axioms BitstringSieve.LeastQuotient.group_cap
#print axioms BitstringSieve.LeastQuotient.two_removals
#print axioms BitstringSieve.LeastQuotient.gains
#print axioms BitstringSieve.LeastQuotient.full_excess
