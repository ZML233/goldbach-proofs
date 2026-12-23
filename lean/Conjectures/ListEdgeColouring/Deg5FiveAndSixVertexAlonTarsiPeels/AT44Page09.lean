import Conjectures.ListEdgeColouring.Deg5FiveAndSixVertexAlonTarsiPeels.AT44Page08
namespace D5PeelAT
open Finset MvPolynomial
theorem stateCount44_090 : walk tail44_03 state44_090 = (-2:ℤ) := by
  apply (memoPair tail44_04 (8,9) state44_090 (-2:ℤ) (0:ℤ) ?_ ?_).trans (by decide +kernel)
  · exact memoYes _ _ _ _ state44_089 _ (by decide +kernel) (by decide +kernel) stateCount44_089
  · exact memoNo _ _ _ _ (by decide +kernel)
theorem stateCount44_091 : walk tail44_02 state44_091 = (-2:ℤ) := by
  apply (memoPair tail44_03 (4,9) state44_091 (-2:ℤ) (0:ℤ) ?_ ?_).trans (by decide +kernel)
  · exact memoYes _ _ _ _ state44_090 _ (by decide +kernel) (by decide +kernel) stateCount44_090
  · exact memoNo _ _ _ _ (by decide +kernel)
theorem stateCount44_092 : walk tail44_01 state44_092 = (-2:ℤ) := by
  apply (memoPair tail44_02 (7,9) state44_092 (-2:ℤ) (0:ℤ) ?_ ?_).trans (by decide +kernel)
  · exact memoYes _ _ _ _ state44_091 _ (by decide +kernel) (by decide +kernel) stateCount44_091
  · exact memoNo _ _ _ _ (by decide +kernel)
theorem stateCount44_093 : walk tail44_11 state44_093 = (-1:ℤ) := by
  decide +kernel
theorem stateCount44_094 : walk tail44_12 state44_094 = (1:ℤ) := by
  decide +kernel
theorem stateCount44_095 : walk tail44_12 state44_095 = (1:ℤ) := by
  decide +kernel
theorem stateCount44_096 : walk tail44_11 state44_096 = (0:ℤ) := by
  apply (memoPair tail44_12 (1,5) state44_096 (1:ℤ) (1:ℤ) ?_ ?_).trans (by decide +kernel)
  · exact memoYes _ _ _ _ state44_094 _ (by decide +kernel) (by decide +kernel) stateCount44_094
  · exact memoYes _ _ _ _ state44_095 _ (by decide +kernel) (by decide +kernel) stateCount44_095
theorem stateCount44_097 : walk tail44_10 state44_097 = (-1:ℤ) := by
  apply (memoPair tail44_11 (4,5) state44_097 (-1:ℤ) (0:ℤ) ?_ ?_).trans (by decide +kernel)
  · exact memoYes _ _ _ _ state44_093 _ (by decide +kernel) (by decide +kernel) stateCount44_093
  · exact memoYes _ _ _ _ state44_096 _ (by decide +kernel) (by decide +kernel) stateCount44_096
theorem stateCount44_098 : walk tail44_12 state44_098 = (0:ℤ) := by
  decide +kernel
theorem stateCount44_099 : walk tail44_12 state44_099 = (0:ℤ) := by
  decide +kernel

end D5PeelAT
