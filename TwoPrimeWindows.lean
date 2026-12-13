module
public import TwoPrimeWindows.SevenThirds
public import TwoPrimeWindows.RowCoding
public import TwoPrimeWindows.RadixBlock
public import TwoPrimeWindows.FourReadings
public import TwoPrimeWindows.StripGaps
public import TwoPrimeWindows.Cubic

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
