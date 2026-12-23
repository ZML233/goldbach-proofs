import Conjectures.ListEdgeColouring.Deg5FiveAndSixVertexAlonTarsiPeels.AT44Page06
namespace D5PeelAT
open Finset MvPolynomial
theorem stateCount44_070 : walk tail44_11 state44_070 = (0:ℤ) := by
  apply (memoPair tail44_12 (1,5) state44_070 (0:ℤ) (0:ℤ) ?_ ?_).trans (by decide +kernel)
  · exact memoYes _ _ _ _ state44_063 _ (by decide +kernel) (by decide +kernel) stateCount44_063
  · exact memoYes _ _ _ _ state44_069 _ (by decide +kernel) (by decide +kernel) stateCount44_069
theorem stateCount44_071 : walk tail44_18 state44_071 = (0:ℤ) := by
  decide +kernel
theorem stateCount44_072 : walk tail44_18 state44_072 = (0:ℤ) := by
  decide +kernel
theorem stateCount44_073 : walk tail44_17 state44_073 = (0:ℤ) := by
  apply (memoPair tail44_18 (2,4) state44_073 (0:ℤ) (0:ℤ) ?_ ?_).trans (by decide +kernel)
  · exact memoYes _ _ _ _ state44_071 _ (by decide +kernel) (by decide +kernel) stateCount44_071
  · exact memoYes _ _ _ _ state44_072 _ (by decide +kernel) (by decide +kernel) stateCount44_072
theorem stateCount44_074 : walk tail44_16 state44_074 = (0:ℤ) := by
  apply (memoPair tail44_17 (0,7) state44_074 (0:ℤ) (0:ℤ) ?_ ?_).trans (by decide +kernel)
  · exact memoNo _ _ _ _ (by decide +kernel)
  · exact memoYes _ _ _ _ state44_073 _ (by decide +kernel) (by decide +kernel) stateCount44_073
theorem stateCount44_075 : walk tail44_16 state44_075 = (2:ℤ) := by
  decide +kernel
theorem stateCount44_076 : walk tail44_15 state44_076 = (-2:ℤ) := by
  apply (memoPair tail44_16 (6,7) state44_076 (0:ℤ) (2:ℤ) ?_ ?_).trans (by decide +kernel)
  · exact memoYes _ _ _ _ state44_074 _ (by decide +kernel) (by decide +kernel) stateCount44_074
  · exact memoYes _ _ _ _ state44_075 _ (by decide +kernel) (by decide +kernel) stateCount44_075
theorem stateCount44_077 : walk tail44_15 state44_077 = (-1:ℤ) := by
  decide +kernel
theorem stateCount44_078 : walk tail44_14 state44_078 = (-1:ℤ) := by
  apply (memoPair tail44_15 (1,7) state44_078 (-2:ℤ) (-1:ℤ) ?_ ?_).trans (by decide +kernel)
  · exact memoYes _ _ _ _ state44_076 _ (by decide +kernel) (by decide +kernel) stateCount44_076
  · exact memoYes _ _ _ _ state44_077 _ (by decide +kernel) (by decide +kernel) stateCount44_077
theorem stateCount44_079 : walk tail44_14 state44_079 = (-1:ℤ) := by
  decide +kernel

end D5PeelAT
