import Conjectures.ListEdgeColouring.Deg5FiveAndSixVertexAlonTarsiPeels.AT44Page10
namespace D5PeelAT
open Finset MvPolynomial
theorem stateCount44_110 : walk tail44_07 state44_110 = (-1:ℤ) := by
  apply (memoPair tail44_08 (8,10) state44_110 (-1:ℤ) (0:ℤ) ?_ ?_).trans (by decide +kernel)
  · exact memoYes _ _ _ _ state44_109 _ (by decide +kernel) (by decide +kernel) stateCount44_109
  · exact memoNo _ _ _ _ (by decide +kernel)
theorem stateCount44_111 : walk tail44_06 state44_111 = (-1:ℤ) := by
  apply (memoPair tail44_07 (7,10) state44_111 (-1:ℤ) (0:ℤ) ?_ ?_).trans (by decide +kernel)
  · exact memoYes _ _ _ _ state44_110 _ (by decide +kernel) (by decide +kernel) stateCount44_110
  · exact memoNo _ _ _ _ (by decide +kernel)
theorem stateCount44_112 : walk tail44_05 state44_112 = (1:ℤ) := by
  apply (memoPair tail44_06 (0,9) state44_112 (0:ℤ) (-1:ℤ) ?_ ?_).trans (by decide +kernel)
  · exact memoNo _ _ _ _ (by decide +kernel)
  · exact memoYes _ _ _ _ state44_111 _ (by decide +kernel) (by decide +kernel) stateCount44_111
theorem stateCount44_113 : walk tail44_11 state44_113 = (1:ℤ) := by
  decide +kernel
theorem stateCount44_114 : walk tail44_11 state44_114 = (1:ℤ) := by
  decide +kernel
theorem stateCount44_115 : walk tail44_10 state44_115 = (0:ℤ) := by
  apply (memoPair tail44_11 (4,5) state44_115 (1:ℤ) (1:ℤ) ?_ ?_).trans (by decide +kernel)
  · exact memoYes _ _ _ _ state44_113 _ (by decide +kernel) (by decide +kernel) stateCount44_113
  · exact memoYes _ _ _ _ state44_114 _ (by decide +kernel) (by decide +kernel) stateCount44_114
theorem stateCount44_116 : walk tail44_11 state44_116 = (-2:ℤ) := by
  decide +kernel
theorem stateCount44_117 : walk tail44_12 state44_117 = (0:ℤ) := by
  decide +kernel
theorem stateCount44_118 : walk tail44_11 state44_118 = (0:ℤ) := by
  apply (memoPair tail44_12 (1,5) state44_118 (0:ℤ) (0:ℤ) ?_ ?_).trans (by decide +kernel)
  · exact memoYes _ _ _ _ state44_117 _ (by decide +kernel) (by decide +kernel) stateCount44_117
  · exact memoNo _ _ _ _ (by decide +kernel)
theorem stateCount44_119 : walk tail44_10 state44_119 = (-2:ℤ) := by
  apply (memoPair tail44_11 (4,5) state44_119 (-2:ℤ) (0:ℤ) ?_ ?_).trans (by decide +kernel)
  · exact memoYes _ _ _ _ state44_116 _ (by decide +kernel) (by decide +kernel) stateCount44_116
  · exact memoYes _ _ _ _ state44_118 _ (by decide +kernel) (by decide +kernel) stateCount44_118

end D5PeelAT
