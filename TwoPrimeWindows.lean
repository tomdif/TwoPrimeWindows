module
public import TwoPrimeWindows.SevenThirds
public import TwoPrimeWindows.RowCoding
public import TwoPrimeWindows.RadixBlock
public import TwoPrimeWindows.FourReadings
public import TwoPrimeWindows.StripGaps
public import TwoPrimeWindows.Cubic
public import TwoPrimeWindows.SecondOrder
public import TwoPrimeWindows.CostValuation
public import TwoPrimeWindows.TreeLower
public import TwoPrimeWindows.ReturnTorus
public import TwoPrimeWindows.ReturnRecords
public import TwoPrimeWindows.ReturnSelection
public import TwoPrimeWindows.ReturnTensor
public import TwoPrimeWindows.ReturnBudget
public import TwoPrimeWindows.ReturnTheorem
public import TwoPrimeWindows.MarkedOne
public import TwoPrimeWindows.ReturnDensity
public import TwoPrimeWindows.ReturnCompletion
public import TwoPrimeWindows.CircleSharp
public import TwoPrimeWindows.ReturnInfinite
public import TwoPrimeWindows.ReturnPrefixes
public import TwoPrimeWindows.CirclePrefixes
public import TwoPrimeWindows.FactorPrefixes
public import TwoPrimeWindows.FactorCost
public import TwoPrimeWindows.FactorAccuracy
public import TwoPrimeWindows.FactorGrowth
public import TwoPrimeWindows.FactorOptional
public import TwoPrimeWindows.FactorCoincidence
public import TwoPrimeWindows.FactorListSharp
public import TwoPrimeWindows.FactorLimitSet
public import TwoPrimeWindows.PairedSchedule
public import TwoPrimeWindows.SeriesCost
public import TwoPrimeWindows.CostPowerGap
public import TwoPrimeWindows.PairedSharp
public import TwoPrimeWindows.CostNoCuts
public import TwoPrimeWindows.CostKnown
public import TwoPrimeWindows.CostGreedy
public import TwoPrimeWindows.CostApproximate
public import TwoPrimeWindows.ArcPolygon
public import TwoPrimeWindows.CostCofinal
public import TwoPrimeWindows.WindowGraph
public import TwoPrimeWindows.WindowMinimal
public import TwoPrimeWindows.WindowInverse
public import TwoPrimeWindows.WindowCounts

/-!
# Two-prime windows

This file audits the main declarations proved in Lean. The graph and
interval arguments have separate proofs and exact Python checkers.
-/

open LocalTransfer.Dyadic.Profile

#print axioms missesHigh_iff
#print axioms missesCenter_iff
#print axioms seven_iff
#print axioms strip_iff
#print axioms exact_strip_threshold
#print axioms hidden_bits
#print axioms three_readings
#print axioms all_strips
#print axioms Schedule.one_per_interval
#print axioms Schedule.integer_iff
#print axioms Schedule.infinite_returns
#print axioms packet_of_center
#print axioms Schedule.recurring_packets

#print axioms Rows.rigid_iff
#print axioms Rows.branchEquiv
#print axioms Rows.children_nonzero
#print axioms Rows.Layout.coding
#print axioms Rows.Layout.independent_symbols
#print axioms Radix.propagate

#print axioms Gaps.interval_to_integer
#print axioms Gaps.integer_to_interval
#print axioms Gaps.excess_iff

#print axioms TwoPrimeWindows.Cubic.cell_update
#print axioms TwoPrimeWindows.Cubic.cell_label
#print axioms TwoPrimeWindows.Cubic.no_endpoint
#print axioms TwoPrimeWindows.Cubic.no_endpoint_step
#print axioms TwoPrimeWindows.Cubic.entry
#print axioms TwoPrimeWindows.Cubic.failed_block
#print axioms TwoPrimeWindows.Cubic.reset

#print axioms residue_cluster
#print axioms Cost.isolation
#print axioms Cost.Base.witness
#print axioms Cost.arc_packing
#print axioms Cost.strict_packing
#print axioms Cost.Base.savings
#print axioms Cost.Savings.estimate
#print axioms Cost.second_order
#print axioms Cost.no_bounded_cost

#print axioms Cost.determine_modulus
#print axioms Cost.cut_rate
#print axioms Cost.chain_difference
#print axioms Cost.Base.power_obstruction
#print axioms Cost.valuation_bound

#print axioms Tree.suffix_dvd
#print axioms Tree.root_bound
#print axioms Tree.extra_bound
#print axioms Tree.detects_all
#print axioms Tree.propagate
#print axioms Tree.supply_identity
#print axioms Tree.extra_divisor
#print axioms Tree.stock_lt
#print axioms Tree.propagate_grid
#print axioms Tree.extension_segment
#print axioms Tree.extension_carry

#print axioms Tree.extension_budget
#print axioms Tree.supply_blocks
#print axioms Tree.preparation_start
#print axioms Tree.finish_stage
#print axioms Tree.make_stage
#print axioms Tree.exists_schedule
#print axioms Tree.Schedule.recognition
#print axioms Tree.Schedule.price
#print axioms Tree.cube_root_schedule

#print axioms Tree.Walk.gain
#print axioms Tree.usable.route
#print axioms Tree.Schedule.lower
#print axioms Tree.cube_root_two_sided

#print axioms TwoPrimeWindows.Returns.choose_position
#print axioms TwoPrimeWindows.Returns.position_bound
#print axioms TwoPrimeWindows.Returns.ExtensionRule.simultaneous
#print axioms TwoPrimeWindows.Returns.ExtensionRule.layers
#print axioms TwoPrimeWindows.Returns.History.advance
#print axioms TwoPrimeWindows.Returns.History.bound
#print axioms TwoPrimeWindows.Returns.Separated.size
#print axioms TwoPrimeWindows.Returns.torus_history_bound

#print axioms TwoPrimeWindows.Returns.Spectrum.Regular.exponent
#print axioms TwoPrimeWindows.Returns.Spectrum.trim_doubles
#print axioms TwoPrimeWindows.Returns.Spectrum.Code.exceptional
#print axioms TwoPrimeWindows.Returns.Spectrum.hits_of_codes
#print axioms TwoPrimeWindows.Returns.record_budget
#print axioms TwoPrimeWindows.Returns.Spectrum.code_of_records

#print axioms TwoPrimeWindows.Returns.Approx.project
#print axioms TwoPrimeWindows.Returns.Orbit.jump_energy
#print axioms TwoPrimeWindows.Returns.Orbit.common_carries
#print axioms TwoPrimeWindows.Returns.Orbit.entries_energy
#print axioms TwoPrimeWindows.Returns.Precision.compare
#print axioms TwoPrimeWindows.Returns.adequate_code
#print axioms TwoPrimeWindows.Returns.orbit_hits
#print axioms TwoPrimeWindows.Returns.advance_orbit

#print axioms TwoPrimeWindows.Returns.sinSq_bounds
#print axioms TwoPrimeWindows.Returns.Kernel.centered
#print axioms TwoPrimeWindows.Returns.Kernel.mean_identity
#print axioms TwoPrimeWindows.Returns.Kernel.start
#print axioms TwoPrimeWindows.Returns.Kernel.regular
#print axioms TwoPrimeWindows.Returns.Trig.complete_grid
#print axioms TwoPrimeWindows.Returns.Trig.expansion
#print axioms TwoPrimeWindows.Returns.Trig.decay
#print axioms TwoPrimeWindows.Returns.Trig.tensor_localized
#print axioms TwoPrimeWindows.Returns.Trig.positive_kernel

#print axioms TwoPrimeWindows.Returns.persistent
#print axioms TwoPrimeWindows.Returns.trim_remove
#print axioms TwoPrimeWindows.Returns.Packed.bound
#print axioms TwoPrimeWindows.Returns.Packed.binary
#print axioms TwoPrimeWindows.Returns.Packed.scaled
#print axioms TwoPrimeWindows.Returns.Sparse.moderate
#print axioms TwoPrimeWindows.Returns.Sparse.persistent
#print axioms TwoPrimeWindows.Returns.TrimCount.advance
#print axioms TwoPrimeWindows.Returns.SingleCount.advance
#print axioms TwoPrimeWindows.Returns.Budget.State.step
#print axioms TwoPrimeWindows.Returns.Budget.finite
#print axioms TwoPrimeWindows.Returns.Budget.find_return

#print axioms TwoPrimeWindows.Returns.Scale.Fits.valid
#print axioms TwoPrimeWindows.Returns.Scale.Fits.paid
#print axioms TwoPrimeWindows.Returns.Scale.return_at_scale
#print axioms TwoPrimeWindows.Returns.near_quadratic
#print axioms TwoPrimeWindows.Returns.Avoids.bound
#print axioms TwoPrimeWindows.Returns.mixed_digits
#print axioms TwoPrimeWindows.Returns.binary_digits
#print axioms TwoPrimeWindows.Returns.detector_bound

#print axioms TwoPrimeWindows.Marked.digit
#print axioms TwoPrimeWindows.Marked.pool
#print axioms TwoPrimeWindows.Marked.upper
#print axioms TwoPrimeWindows.Marked.gap_lower
#print axioms TwoPrimeWindows.Marked.lower
#print axioms TwoPrimeWindows.Marked.Slim.step
#print axioms TwoPrimeWindows.Marked.slim
#print axioms TwoPrimeWindows.Marked.full_grid
#print axioms TwoPrimeWindows.Marked.two_lists
#print axioms TwoPrimeWindows.Marked.extended
#print axioms TwoPrimeWindows.Marked.grid_upper
#print axioms TwoPrimeWindows.Marked.real_upper
#print axioms TwoPrimeWindows.Marked.two_intervals
#print axioms TwoPrimeWindows.Marked.full_closed
#print axioms TwoPrimeWindows.Marked.one_grid
#print axioms TwoPrimeWindows.Marked.one_real

#print axioms TwoPrimeWindows.Returns.Kernel.upper_mean_count
#print axioms TwoPrimeWindows.Returns.Kernel.regular_count
#print axioms TwoPrimeWindows.Returns.Orbit.total_variation
#print axioms TwoPrimeWindows.Returns.capture_phases
#print axioms TwoPrimeWindows.Returns.Orbit.capture
#print axioms TwoPrimeWindows.Returns.Captured.compare
#print axioms TwoPrimeWindows.Returns.Captured.code
#print axioms TwoPrimeWindows.Returns.Captured.hits
#print axioms TwoPrimeWindows.Returns.Budget.State.deletions
#print axioms TwoPrimeWindows.Returns.Budget.condition
#print axioms TwoPrimeWindows.Returns.Budget.proportion
#print axioms TwoPrimeWindows.Returns.Budget.Capacity.cover
#print axioms TwoPrimeWindows.Returns.Scale.Fits.capacity
#print axioms TwoPrimeWindows.Returns.conditional_proportion
#print axioms TwoPrimeWindows.Returns.uniform_proportion
#print axioms TwoPrimeWindows.Returns.many_returns
#print axioms TwoPrimeWindows.Returns.mixed_proportion
#print axioms TwoPrimeWindows.Returns.binary_proportion

#print axioms TwoPrimeWindows.Returns.Budget.stable
#print axioms TwoPrimeWindows.Returns.Kernel.shifted_many
#print axioms TwoPrimeWindows.Returns.Adequate.omitted
#print axioms TwoPrimeWindows.Returns.Spectrum.retain_score
#print axioms TwoPrimeWindows.Returns.Kernel.control
#print axioms TwoPrimeWindows.Returns.Budget.select
#print axioms TwoPrimeWindows.Returns.Scale.Fits.correction_bound
#print axioms TwoPrimeWindows.Returns.correction_positions
#print axioms TwoPrimeWindows.Returns.many_completions
#print axioms TwoPrimeWindows.Returns.universal_completion
#print axioms TwoPrimeWindows.Returns.approximate_sublist
#print axioms TwoPrimeWindows.Returns.full_projection
#print axioms TwoPrimeWindows.Returns.Avoids.all_ones

#print axioms TwoPrimeWindows.Returns.Circle.large
#print axioms TwoPrimeWindows.Returns.Circle.small
#print axioms TwoPrimeWindows.Returns.Circle.length_bound
#print axioms TwoPrimeWindows.Returns.Circle.multiplier_bound
#print axioms TwoPrimeWindows.Returns.Circle.upper
#print axioms TwoPrimeWindows.Returns.Circle.obstruction
#print axioms TwoPrimeWindows.Returns.Circle.lower
#print axioms TwoPrimeWindows.Returns.Circle.sharp

#print axioms TwoPrimeWindows.Returns.Budget.certify
#print axioms TwoPrimeWindows.Returns.certified_positions
#print axioms TwoPrimeWindows.Returns.Orbit.settle_finite
#print axioms TwoPrimeWindows.Returns.Certificate.persist
#print axioms TwoPrimeWindows.Returns.lasting_controls
#print axioms TwoPrimeWindows.Returns.infinite_completions
#print axioms TwoPrimeWindows.Returns.infinite_completion

#print axioms TwoPrimeWindows.Returns.Orbit.capture_all
#print axioms TwoPrimeWindows.Returns.Budget.Capacity.cover_all
#print axioms TwoPrimeWindows.Returns.Budget.stable_prefixes
#print axioms TwoPrimeWindows.Returns.Budget.certify_prefixes
#print axioms TwoPrimeWindows.Returns.frequent_restrictions
#print axioms TwoPrimeWindows.Returns.prefix_certificates
#print axioms TwoPrimeWindows.Returns.prefix_controls
#print axioms TwoPrimeWindows.Returns.prefix_completions
#print axioms TwoPrimeWindows.Returns.prefix_completion

#print axioms TwoPrimeWindows.Returns.Circle.full_jumps
#print axioms TwoPrimeWindows.Returns.Circle.prefix_length
#print axioms TwoPrimeWindows.Returns.Circle.prefix_upper
#print axioms TwoPrimeWindows.Returns.Circle.prefix_sharp
#print axioms TwoPrimeWindows.Returns.Circle.infinite_sharp

#print axioms TwoPrimeWindows.Returns.Budget.Work.prefixes
#print axioms TwoPrimeWindows.Returns.Budget.Coverage.work
#print axioms TwoPrimeWindows.Returns.Factor.Between.score_bound
#print axioms TwoPrimeWindows.Returns.Factor.work
#print axioms TwoPrimeWindows.Returns.Factor.control
#print axioms TwoPrimeWindows.Returns.Factor.choose_prefixes
#print axioms TwoPrimeWindows.Returns.Factor.prefix_controls
#print axioms TwoPrimeWindows.Returns.Factor.prefix_completion
#print axioms TwoPrimeWindows.Returns.Factor.divisor_completion

#print axioms TwoPrimeWindows.Returns.Factor.Dual.classification
#print axioms TwoPrimeWindows.Returns.Factor.Dual.between_iff
#print axioms TwoPrimeWindows.Returns.Factor.Dual.exact_split
#print axioms TwoPrimeWindows.Returns.Factor.Scalar.Weights.prefix_mask
#print axioms TwoPrimeWindows.Returns.Factor.Scalar.Weights.fixed_mask
#print axioms TwoPrimeWindows.Returns.Factor.Scalar.fixed_upper
#print axioms TwoPrimeWindows.Returns.Factor.Scalar.prefix_upper
#print axioms TwoPrimeWindows.Returns.Factor.Scalar.alphabet_upper
#print axioms TwoPrimeWindows.Returns.Factor.Scalar.fixed_lower
#print axioms TwoPrimeWindows.Returns.Factor.Scalar.prefix_lower
#print axioms TwoPrimeWindows.Returns.Factor.Scalar.alphabet_lower
#print axioms TwoPrimeWindows.Returns.Factor.Scalar.fixed_cost
#print axioms TwoPrimeWindows.Returns.Factor.Scalar.prefix_cost
#print axioms TwoPrimeWindows.Returns.Factor.Scalar.difference
#print axioms TwoPrimeWindows.Returns.Factor.Scalar.separation

#print axioms TwoPrimeWindows.Returns.Factor.Scalar.Fractional.two
#print axioms TwoPrimeWindows.Returns.Factor.Scalar.Weights.adjust_mask
#print axioms TwoPrimeWindows.Returns.Factor.Scalar.Weights.tight_mask
#print axioms TwoPrimeWindows.Returns.Factor.Scalar.tight_upper
#print axioms TwoPrimeWindows.Returns.Factor.Scalar.Cycle.tight_lower
#print axioms TwoPrimeWindows.Returns.Factor.Scalar.tight_alphabet_lower
#print axioms TwoPrimeWindows.Returns.Factor.Scalar.prefix_window
#print axioms TwoPrimeWindows.Returns.Factor.Scalar.compare_rules
#print axioms TwoPrimeWindows.Returns.Factor.Scalar.three_steps
#print axioms TwoPrimeWindows.Returns.Factor.Scalar.full_window
#print axioms TwoPrimeWindows.Returns.Factor.Scalar.gap_full
#print axioms TwoPrimeWindows.Returns.Factor.Scalar.gap_from_34
#print axioms TwoPrimeWindows.Returns.Factor.Scalar.single_window
#print axioms TwoPrimeWindows.Returns.Factor.Scalar.pair_window
#print axioms TwoPrimeWindows.Returns.Factor.Scalar.doubling_cost

#print axioms TwoPrimeWindows.Returns.Factor.Scalar.Admissible.forbid_signed
#print axioms TwoPrimeWindows.Returns.Factor.Scalar.Weights.capped_count
#print axioms TwoPrimeWindows.Returns.Factor.Scalar.fixed_upper_accurate
#print axioms TwoPrimeWindows.Returns.Factor.Scalar.Cycle.exclude
#print axioms TwoPrimeWindows.Returns.Factor.Scalar.Cycle.reserve_mass
#print axioms TwoPrimeWindows.Returns.Factor.Scalar.Cycle.specified_lower
#print axioms TwoPrimeWindows.Returns.Factor.Scalar.specified_test
#print axioms TwoPrimeWindows.Returns.Factor.Scalar.fixed_window
#print axioms TwoPrimeWindows.Returns.Factor.Scalar.same_extremes
#print axioms TwoPrimeWindows.Returns.Factor.Scalar.two_steps
#print axioms TwoPrimeWindows.Returns.Factor.Scalar.Cycle.nearest
#print axioms TwoPrimeWindows.Returns.Factor.Scalar.Cycle.upward
#print axioms TwoPrimeWindows.Returns.Factor.Scalar.Cycle.precise_lower
#print axioms TwoPrimeWindows.Returns.Factor.Scalar.precise_test
#print axioms TwoPrimeWindows.Returns.Factor.Scalar.prefix_eleven
#print axioms TwoPrimeWindows.Returns.Factor.Scalar.same_three
#print axioms TwoPrimeWindows.Returns.Factor.Scalar.three_steps_precise
#print axioms TwoPrimeWindows.Returns.Factor.Scalar.gap_window
#print axioms TwoPrimeWindows.Returns.Factor.Scalar.gap_from_end
#print axioms TwoPrimeWindows.Returns.Factor.Scalar.linear_gap
#print axioms TwoPrimeWindows.Returns.Factor.Scalar.universal_separation
#print axioms TwoPrimeWindows.Returns.Factor.Scalar.full_gap_window
#print axioms TwoPrimeWindows.Returns.Factor.Scalar.full_separation
#print axioms TwoPrimeWindows.Returns.Factor.Scalar.rate_compare
#print axioms TwoPrimeWindows.Returns.Factor.Scalar.rate_tie
#print axioms TwoPrimeWindows.Returns.Factor.Scalar.FirstLarge.peak
#print axioms TwoPrimeWindows.Returns.Factor.Scalar.gap_scale_center
#print axioms TwoPrimeWindows.Returns.Factor.Scalar.gap_scale
#print axioms TwoPrimeWindows.Returns.Factor.Scalar.large_minimum
#print axioms TwoPrimeWindows.Returns.Factor.Scalar.sparse_prefix
#print axioms TwoPrimeWindows.Returns.Factor.Scalar.sparse_center
#print axioms TwoPrimeWindows.Returns.Factor.Scalar.two_and_sparse

#print axioms TwoPrimeWindows.Returns.Factor.Scalar.Price.fixed_mono
#print axioms TwoPrimeWindows.Returns.Factor.Scalar.Price.prefix_mono
#print axioms TwoPrimeWindows.Returns.Factor.Scalar.Price.constant_interval
#print axioms TwoPrimeWindows.Returns.Factor.Scalar.Price.optional_letters

#print axioms TwoPrimeWindows.Returns.Factor.Scalar.Price.flat_count
#print axioms TwoPrimeWindows.Returns.Factor.Scalar.Price.many_equal
#print axioms TwoPrimeWindows.Returns.Factor.Scalar.Price.exact_coincidence

#print axioms TwoPrimeWindows.Returns.Factor.Scalar.Price.admitted
#print axioms TwoPrimeWindows.Returns.Factor.Scalar.Price.realizes
#print axioms TwoPrimeWindows.Returns.Factor.Scalar.Price.admitted_iff
#print axioms TwoPrimeWindows.Returns.Factor.Scalar.Price.table_ok
#print axioms TwoPrimeWindows.Returns.Factor.Scalar.Price.initial_values
#print axioms TwoPrimeWindows.Returns.Factor.Scalar.Price.exact_near
#print axioms TwoPrimeWindows.Returns.Factor.Scalar.Price.near_bounds
#print axioms TwoPrimeWindows.Returns.Factor.Scalar.Price.compare_entries
#print axioms TwoPrimeWindows.Returns.Factor.Scalar.Price.value_eq_iff
#print axioms TwoPrimeWindows.Returns.Factor.Scalar.Price.distinct
#print axioms TwoPrimeWindows.Returns.Factor.Scalar.Price.closest
#print axioms TwoPrimeWindows.Returns.Factor.Scalar.Price.resolution_iff
#print axioms TwoPrimeWindows.Returns.Factor.Scalar.Price.prefix_inverse
#print axioms TwoPrimeWindows.Returns.Factor.Scalar.Price.spacing_realized
#print axioms TwoPrimeWindows.Returns.Factor.Scalar.Price.joint_formula
#print axioms TwoPrimeWindows.Returns.Factor.Scalar.Price.joint_resolution_iff
#print axioms TwoPrimeWindows.Returns.Factor.Scalar.Price.joint_inverse
#print axioms TwoPrimeWindows.Returns.Factor.Scalar.Price.at_most_66
#print axioms TwoPrimeWindows.Returns.Factor.Scalar.Price.sharp_66
#print axioms TwoPrimeWindows.Returns.Factor.Scalar.Price.common_budget

#print axioms TwoPrimeWindows.Returns.Factor.Scalar.Price.size_bounds
#print axioms TwoPrimeWindows.Returns.Factor.Scalar.Price.value_zero_iff
#print axioms TwoPrimeWindows.Returns.Factor.Scalar.Price.eventual_key
#print axioms TwoPrimeWindows.Returns.Factor.Scalar.Price.alternatives
#print axioms TwoPrimeWindows.Returns.Factor.Scalar.Price.gap_alternatives
#print axioms TwoPrimeWindows.Returns.Factor.Scalar.Price.excess_iff_gap
#print axioms TwoPrimeWindows.Returns.Factor.Scalar.Price.gap_limits

#print axioms Paired.Word.rigid
#print axioms Paired.word_of_misses
#print axioms Paired.choose_setup
#print axioms Paired.Setup.first_word
#print axioms Paired.coupling
#print axioms Paired.Setup.supply_unique
#print axioms Paired.Setup.two_chains
#print axioms Paired.Setup.extension_carry
#print axioms Paired.Setup.trace_pair
#print axioms Paired.Setup.block
#print axioms Paired.build_run
#print axioms Paired.build_cycle
#print axioms Paired.schedule
#print axioms Paired.Plan.price
#print axioms Paired.Plan.lower
#print axioms Paired.log_log_schedule

#print axioms Tree.Series.recognition
#print axioms Tree.Series.price_at
#print axioms Tree.Series.lower_at

#print axioms Cost.short_loss
#print axioms Cost.local_selection
#print axioms Cost.Base.local_pack
#print axioms Cost.Base.to_next
#print axioms Cost.Base.to_inside
#print axioms Cost.CutSeries.bounded_loss
#print axioms Cost.CutSeries.moderate
#print axioms Cost.PowerCuts.lower

#print axioms Paired.NearCuts.append
#print axioms Paired.Plan.power_cuts
#print axioms Paired.power_schedule

#print axioms Cost.harmonic_pow
#print axioms Cost.ContainsSmall.image_bound
#print axioms Cost.ContainsSmall.log_loss
#print axioms Cost.reserved_selection
#print axioms Cost.packet_selection
#print axioms Cost.ContainsSmall.selection
#print axioms Cost.Savings.estimate_any
#print axioms Cost.Isolated.reads
#print axioms Cost.Reads.savings
#print axioms Cost.Isolated.summable_recovery
#print axioms Cost.Isolated.recovery
#print axioms Cost.rigid_subpower
#print axioms Cost.PowerReads.lower
#print axioms Cost.PowerCuts.reads
#print axioms Cost.Insertions.choose_extra
#print axioms Cost.Insertions.Added.no_cut
#print axioms Cost.Insertions.without_cuts

#print axioms Cost.recovers_iff_dvd

#print axioms Cost.greedy_optimal

#print axioms Cost.Arc.make
#print axioms Cost.Arc.Cycle.strict
#print axioms Cost.Arc.Cycle.mass
#print axioms Cost.Arc.Cycle.heavy
#print axioms Cost.Arc.Cycle.tail_bound
#print axioms Cost.Arc.Cycle.turn_bound
#print axioms Cost.Arc.Cycle.list_bound
#print axioms Cost.Arc.concentration
#print axioms Cost.Arc.select
#print axioms Cost.Recovers.narrow
#print axioms Cost.Narrow.capture
#print axioms Cost.Captures.select
#print axioms Cost.Gains.retains
#print axioms Cost.Isolated.gains_summable
#print axioms Cost.Isolated.gains
#print axioms Cost.PowerReads.narrow
#print axioms Cost.PowerNarrow.capture
#print axioms Cost.PowerCapture.lower

#print axioms Cost.Arc.polygon
#print axioms Cost.Arc.endpoint

#print axioms Cost.Isolated.zero_gains
#print axioms Cost.Isolated.cofinal_gains
#print axioms Cost.cofinal_divergence
#print axioms Cost.zero_divergence

#print axioms Windows.step
#print axioms Windows.block_sum
#print axioms Windows.Sink.rotation
#print axioms Windows.Sink.average
#print axioms Windows.Acyclic.product
#print axioms Windows.Acyclic.flat
#print axioms Windows.Binary.vanish
#print axioms Windows.pair_positive
#print axioms Windows.directed_positive
#print axioms Windows.Binary.no_pair
#print axioms Windows.Binary.acyclic
#print axioms Windows.flat_iff_acyclic
#print axioms Windows.binary_iff_flat
#print axioms Windows.Flat.sub
#print axioms Windows.flat_iff_product

#print axioms Windows.PairwiseFlat.no_pair
#print axioms Windows.Valid.exponent
#print axioms Windows.Valid.prime
#print axioms Windows.Valid.witness
#print axioms Windows.NoPair.common
#print axioms Windows.pair_test
#print axioms Windows.NoPair.period
#print axioms Windows.PairwiseFlat.period
#print axioms Windows.extract
#print axioms Windows.Minimal.outgoing
#print axioms Windows.Minimal.source
#print axioms Windows.Minimal.unique
#print axioms Windows.Minimal.no_pair
#print axioms Windows.Minimal.bound
#print axioms Windows.small_test

#print axioms Windows.Tour.minimal
#print axioms Windows.Minimal.tour
#print axioms Windows.Tour.assigned
#print axioms Windows.Tour.pattern
#print axioms Windows.part_dvd
#print axioms Windows.part_iff
#print axioms Windows.HasWidths.denom_eq
#print axioms Windows.linked_widths
#print axioms Windows.Tour.valid
#print axioms Windows.Pattern.edge
#print axioms Windows.Pattern.follows
#print axioms Windows.first_iff
#print axioms Windows.Possible.build
#print axioms Windows.classify
#print axioms Windows.minimum

#print axioms Windows.hits_card
#print axioms Windows.Tour.all
#print axioms Windows.Linked.same
#print axioms Windows.Linked.inject
#print axioms Windows.Linked.upper
#print axioms Windows.initial
#print axioms Windows.shifted
#print axioms Windows.two_remainders
#print axioms Windows.Linked.interval
#print axioms Windows.Linked.slide
#print axioms Windows.Linked.spectrum
#print axioms Windows.Pattern.linked
#print axioms Windows.Pattern.not_dvd
#print axioms Windows.Pattern.slide
#print axioms Windows.Pattern.spectrum
