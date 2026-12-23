import Conjectures.ListEdgeColouring.Deg5FiveAndSixVertexAlonTarsiPeels.AT44Page03
namespace D5PeelAT
open Finset MvPolynomial
theorem stateCount44_040 : walk tail44_15 state44_040 = (0:ℤ) := by
  apply (memoPair tail44_16 (6,7) state44_040 (1:ℤ) (1:ℤ) ?_ ?_).trans (by decide +kernel)
  · exact memoYes _ _ _ _ state44_038 _ (by decide +kernel) (by decide +kernel) stateCount44_038
  · exact memoYes _ _ _ _ state44_039 _ (by decide +kernel) (by decide +kernel) stateCount44_039
theorem stateCount44_041 : walk tail44_15 state44_041 = (0:ℤ) := by
  decide +kernel
theorem stateCount44_042 : walk tail44_14 state44_042 = (0:ℤ) := by
  apply (memoPair tail44_15 (1,7) state44_042 (0:ℤ) (0:ℤ) ?_ ?_).trans (by decide +kernel)
  · exact memoYes _ _ _ _ state44_040 _ (by decide +kernel) (by decide +kernel) stateCount44_040
  · exact memoYes _ _ _ _ state44_041 _ (by decide +kernel) (by decide +kernel) stateCount44_041
theorem stateCount44_043 : walk tail44_14 state44_043 = (0:ℤ) := by
  decide +kernel
theorem stateCount44_044 : walk tail44_13 state44_044 = (0:ℤ) := by
  apply (memoPair tail44_14 (2,7) state44_044 (0:ℤ) (0:ℤ) ?_ ?_).trans (by decide +kernel)
  · exact memoYes _ _ _ _ state44_042 _ (by decide +kernel) (by decide +kernel) stateCount44_042
  · exact memoYes _ _ _ _ state44_043 _ (by decide +kernel) (by decide +kernel) stateCount44_043
theorem stateCount44_045 : walk tail44_12 state44_045 = (0:ℤ) := by
  apply (memoPair tail44_13 (3,5) state44_045 (0:ℤ) (0:ℤ) ?_ ?_).trans (by decide +kernel)
  · exact memoNo _ _ _ _ (by decide +kernel)
  · exact memoYes _ _ _ _ state44_044 _ (by decide +kernel) (by decide +kernel) stateCount44_044
theorem stateCount44_046 : walk tail44_16 state44_046 = (-1:ℤ) := by
  decide +kernel
theorem stateCount44_047 : walk tail44_16 state44_047 = (-1:ℤ) := by
  decide +kernel
theorem stateCount44_048 : walk tail44_15 state44_048 = (0:ℤ) := by
  apply (memoPair tail44_16 (6,7) state44_048 (-1:ℤ) (-1:ℤ) ?_ ?_).trans (by decide +kernel)
  · exact memoYes _ _ _ _ state44_046 _ (by decide +kernel) (by decide +kernel) stateCount44_046
  · exact memoYes _ _ _ _ state44_047 _ (by decide +kernel) (by decide +kernel) stateCount44_047
theorem stateCount44_049 : walk tail44_15 state44_049 = (1:ℤ) := by
  decide +kernel

end D5PeelAT
