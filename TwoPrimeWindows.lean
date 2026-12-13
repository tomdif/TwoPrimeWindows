module
public import TwoPrimeWindows.SevenThirds
public import TwoPrimeWindows.MiddleHidden
public import TwoPrimeWindows.OnePerInterval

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
