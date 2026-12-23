import Conjectures.ListEdgeColouring.Deg5FiveAndSixVertexAlonTarsiPeels.AT44Page13
namespace D5PeelAT
open Finset MvPolynomial
theorem stateCount44_140 : walk tail44_10 state44_140 = (1:ℤ) := by
  apply (memoPair tail44_11 (4,5) state44_140 (1:ℤ) (0:ℤ) ?_ ?_).trans (by decide +kernel)
  · exact memoYes _ _ _ _ state44_138 _ (by decide +kernel) (by decide +kernel) stateCount44_138
  · exact memoYes _ _ _ _ state44_139 _ (by decide +kernel) (by decide +kernel) stateCount44_139
theorem stateCount44_141 : walk tail44_09 state44_141 = (-1:ℤ) := by
  apply (memoPair tail44_10 (2,5) state44_141 (0:ℤ) (1:ℤ) ?_ ?_).trans (by decide +kernel)
  · exact memoYes _ _ _ _ state44_135 _ (by decide +kernel) (by decide +kernel) stateCount44_135
  · exact memoYes _ _ _ _ state44_140 _ (by decide +kernel) (by decide +kernel) stateCount44_140
theorem stateCount44_142 : walk tail44_08 state44_142 = (-1:ℤ) := by
  apply (memoPair tail44_09 (6,10) state44_142 (-1:ℤ) (0:ℤ) ?_ ?_).trans (by decide +kernel)
  · exact memoYes _ _ _ _ state44_141 _ (by decide +kernel) (by decide +kernel) stateCount44_141
  · exact memoNo _ _ _ _ (by decide +kernel)
theorem stateCount44_143 : walk tail44_07 state44_143 = (-1:ℤ) := by
  apply (memoPair tail44_08 (8,10) state44_143 (-1:ℤ) (0:ℤ) ?_ ?_).trans (by decide +kernel)
  · exact memoYes _ _ _ _ state44_142 _ (by decide +kernel) (by decide +kernel) stateCount44_142
  · exact memoNo _ _ _ _ (by decide +kernel)
theorem stateCount44_144 : walk tail44_06 state44_144 = (-1:ℤ) := by
  apply (memoPair tail44_07 (7,10) state44_144 (-1:ℤ) (0:ℤ) ?_ ?_).trans (by decide +kernel)
  · exact memoYes _ _ _ _ state44_143 _ (by decide +kernel) (by decide +kernel) stateCount44_143
  · exact memoNo _ _ _ _ (by decide +kernel)
theorem stateCount44_145 : walk tail44_05 state44_145 = (-1:ℤ) := by
  apply (memoPair tail44_06 (0,9) state44_145 (-1:ℤ) (0:ℤ) ?_ ?_).trans (by decide +kernel)
  · exact memoYes _ _ _ _ state44_144 _ (by decide +kernel) (by decide +kernel) stateCount44_144
  · exact memoNo _ _ _ _ (by decide +kernel)
theorem stateCount44_146 : walk tail44_04 state44_146 = (-1:ℤ) := by
  apply (memoPair tail44_05 (3,9) state44_146 (-1:ℤ) (0:ℤ) ?_ ?_).trans (by decide +kernel)
  · exact memoYes _ _ _ _ state44_145 _ (by decide +kernel) (by decide +kernel) stateCount44_145
  · exact memoNo _ _ _ _ (by decide +kernel)
theorem stateCount44_147 : walk tail44_03 state44_147 = (-1:ℤ) := by
  apply (memoPair tail44_04 (8,9) state44_147 (-1:ℤ) (0:ℤ) ?_ ?_).trans (by decide +kernel)
  · exact memoYes _ _ _ _ state44_146 _ (by decide +kernel) (by decide +kernel) stateCount44_146
  · exact memoNo _ _ _ _ (by decide +kernel)
theorem stateCount44_148 : walk tail44_02 state44_148 = (0:ℤ) := by
  apply (memoPair tail44_03 (4,9) state44_148 (-1:ℤ) (-1:ℤ) ?_ ?_).trans (by decide +kernel)
  · exact memoYes _ _ _ _ state44_130 _ (by decide +kernel) (by decide +kernel) stateCount44_130
  · exact memoYes _ _ _ _ state44_147 _ (by decide +kernel) (by decide +kernel) stateCount44_147
theorem stateCount44_149 : walk tail44_06 state44_149 = (0:ℤ) := by
  apply (memoPair tail44_07 (7,10) state44_149 (0:ℤ) (0:ℤ) ?_ ?_).trans (by decide +kernel)
  · exact memoYes _ _ _ _ state44_086 _ (by decide +kernel) (by decide +kernel) stateCount44_086
  · exact memoNo _ _ _ _ (by decide +kernel)

end D5PeelAT
