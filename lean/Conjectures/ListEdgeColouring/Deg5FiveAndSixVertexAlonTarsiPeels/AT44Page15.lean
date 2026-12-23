import Conjectures.ListEdgeColouring.Deg5FiveAndSixVertexAlonTarsiPeels.AT44Page14
namespace D5PeelAT
open Finset MvPolynomial
theorem stateCount44_150 : walk tail44_05 state44_150 = (0:ℤ) := by
  apply (memoPair tail44_06 (0,9) state44_150 (0:ℤ) (0:ℤ) ?_ ?_).trans (by decide +kernel)
  · exact memoYes _ _ _ _ state44_149 _ (by decide +kernel) (by decide +kernel) stateCount44_149
  · exact memoNo _ _ _ _ (by decide +kernel)
theorem stateCount44_151 : walk tail44_04 state44_151 = (0:ℤ) := by
  apply (memoPair tail44_05 (3,9) state44_151 (0:ℤ) (0:ℤ) ?_ ?_).trans (by decide +kernel)
  · exact memoYes _ _ _ _ state44_150 _ (by decide +kernel) (by decide +kernel) stateCount44_150
  · exact memoNo _ _ _ _ (by decide +kernel)
theorem stateCount44_152 : walk tail44_03 state44_152 = (0:ℤ) := by
  apply (memoPair tail44_04 (8,9) state44_152 (0:ℤ) (0:ℤ) ?_ ?_).trans (by decide +kernel)
  · exact memoYes _ _ _ _ state44_151 _ (by decide +kernel) (by decide +kernel) stateCount44_151
  · exact memoNo _ _ _ _ (by decide +kernel)
theorem stateCount44_153 : walk tail44_02 state44_153 = (0:ℤ) := by
  apply (memoPair tail44_03 (4,9) state44_153 (0:ℤ) (0:ℤ) ?_ ?_).trans (by decide +kernel)
  · exact memoYes _ _ _ _ state44_152 _ (by decide +kernel) (by decide +kernel) stateCount44_152
  · exact memoNo _ _ _ _ (by decide +kernel)
theorem stateCount44_154 : walk tail44_01 state44_154 = (0:ℤ) := by
  apply (memoPair tail44_02 (7,9) state44_154 (0:ℤ) (0:ℤ) ?_ ?_).trans (by decide +kernel)
  · exact memoYes _ _ _ _ state44_148 _ (by decide +kernel) (by decide +kernel) stateCount44_148
  · exact memoYes _ _ _ _ state44_153 _ (by decide +kernel) (by decide +kernel) stateCount44_153
theorem stateCount44_155 : walk tail44_00 state44_155 = (-2:ℤ) := by
  apply (memoPair tail44_01 (9,10) state44_155 (-2:ℤ) (0:ℤ) ?_ ?_).trans (by decide +kernel)
  · exact memoYes _ _ _ _ state44_092 _ (by decide +kernel) (by decide +kernel) stateCount44_092
  · exact memoYes _ _ _ _ state44_154 _ (by decide +kernel) (by decide +kernel) stateCount44_154

end D5PeelAT
