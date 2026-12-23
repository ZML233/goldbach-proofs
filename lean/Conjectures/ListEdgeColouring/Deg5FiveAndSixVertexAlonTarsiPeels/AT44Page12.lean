import Conjectures.ListEdgeColouring.Deg5FiveAndSixVertexAlonTarsiPeels.AT44Page11
namespace D5PeelAT
open Finset MvPolynomial
theorem stateCount44_120 : walk tail44_09 state44_120 = (2:ℤ) := by
  apply (memoPair tail44_10 (2,5) state44_120 (0:ℤ) (-2:ℤ) ?_ ?_).trans (by decide +kernel)
  · exact memoYes _ _ _ _ state44_115 _ (by decide +kernel) (by decide +kernel) stateCount44_115
  · exact memoYes _ _ _ _ state44_119 _ (by decide +kernel) (by decide +kernel) stateCount44_119
theorem stateCount44_121 : walk tail44_08 state44_121 = (2:ℤ) := by
  apply (memoPair tail44_09 (6,10) state44_121 (2:ℤ) (0:ℤ) ?_ ?_).trans (by decide +kernel)
  · exact memoYes _ _ _ _ state44_120 _ (by decide +kernel) (by decide +kernel) stateCount44_120
  · exact memoNo _ _ _ _ (by decide +kernel)
theorem stateCount44_122 : walk tail44_07 state44_122 = (2:ℤ) := by
  apply (memoPair tail44_08 (8,10) state44_122 (2:ℤ) (0:ℤ) ?_ ?_).trans (by decide +kernel)
  · exact memoYes _ _ _ _ state44_121 _ (by decide +kernel) (by decide +kernel) stateCount44_121
  · exact memoNo _ _ _ _ (by decide +kernel)
theorem stateCount44_123 : walk tail44_06 state44_123 = (2:ℤ) := by
  apply (memoPair tail44_07 (7,10) state44_123 (2:ℤ) (0:ℤ) ?_ ?_).trans (by decide +kernel)
  · exact memoYes _ _ _ _ state44_122 _ (by decide +kernel) (by decide +kernel) stateCount44_122
  · exact memoNo _ _ _ _ (by decide +kernel)
theorem stateCount44_124 : walk tail44_05 state44_124 = (2:ℤ) := by
  apply (memoPair tail44_06 (0,9) state44_124 (2:ℤ) (0:ℤ) ?_ ?_).trans (by decide +kernel)
  · exact memoYes _ _ _ _ state44_123 _ (by decide +kernel) (by decide +kernel) stateCount44_123
  · exact memoNo _ _ _ _ (by decide +kernel)
theorem stateCount44_125 : walk tail44_04 state44_125 = (-1:ℤ) := by
  apply (memoPair tail44_05 (3,9) state44_125 (1:ℤ) (2:ℤ) ?_ ?_).trans (by decide +kernel)
  · exact memoYes _ _ _ _ state44_112 _ (by decide +kernel) (by decide +kernel) stateCount44_112
  · exact memoYes _ _ _ _ state44_124 _ (by decide +kernel) (by decide +kernel) stateCount44_124
theorem stateCount44_126 : walk tail44_07 state44_126 = (0:ℤ) := by
  apply (memoPair tail44_08 (8,10) state44_126 (0:ℤ) (0:ℤ) ?_ ?_).trans (by decide +kernel)
  · exact memoYes _ _ _ _ state44_031 _ (by decide +kernel) (by decide +kernel) stateCount44_031
  · exact memoNo _ _ _ _ (by decide +kernel)
theorem stateCount44_127 : walk tail44_06 state44_127 = (0:ℤ) := by
  apply (memoPair tail44_07 (7,10) state44_127 (0:ℤ) (0:ℤ) ?_ ?_).trans (by decide +kernel)
  · exact memoYes _ _ _ _ state44_126 _ (by decide +kernel) (by decide +kernel) stateCount44_126
  · exact memoNo _ _ _ _ (by decide +kernel)
theorem stateCount44_128 : walk tail44_05 state44_128 = (0:ℤ) := by
  apply (memoPair tail44_06 (0,9) state44_128 (0:ℤ) (0:ℤ) ?_ ?_).trans (by decide +kernel)
  · exact memoYes _ _ _ _ state44_127 _ (by decide +kernel) (by decide +kernel) stateCount44_127
  · exact memoNo _ _ _ _ (by decide +kernel)
theorem stateCount44_129 : walk tail44_04 state44_129 = (0:ℤ) := by
  apply (memoPair tail44_05 (3,9) state44_129 (0:ℤ) (0:ℤ) ?_ ?_).trans (by decide +kernel)
  · exact memoYes _ _ _ _ state44_128 _ (by decide +kernel) (by decide +kernel) stateCount44_128
  · exact memoNo _ _ _ _ (by decide +kernel)

end D5PeelAT
