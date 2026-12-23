import Conjectures.ListEdgeColouring.Deg5FiveAndSixVertexAlonTarsiPeels.AT44Page12
namespace D5PeelAT
open Finset MvPolynomial
theorem stateCount44_130 : walk tail44_03 state44_130 = (-1:ℤ) := by
  apply (memoPair tail44_04 (8,9) state44_130 (-1:ℤ) (0:ℤ) ?_ ?_).trans (by decide +kernel)
  · exact memoYes _ _ _ _ state44_125 _ (by decide +kernel) (by decide +kernel) stateCount44_125
  · exact memoYes _ _ _ _ state44_129 _ (by decide +kernel) (by decide +kernel) stateCount44_129
theorem stateCount44_131 : walk tail44_11 state44_131 = (0:ℤ) := by
  decide +kernel
theorem stateCount44_132 : walk tail44_12 state44_132 = (-1:ℤ) := by
  decide +kernel
theorem stateCount44_133 : walk tail44_12 state44_133 = (-1:ℤ) := by
  decide +kernel
theorem stateCount44_134 : walk tail44_11 state44_134 = (0:ℤ) := by
  apply (memoPair tail44_12 (1,5) state44_134 (-1:ℤ) (-1:ℤ) ?_ ?_).trans (by decide +kernel)
  · exact memoYes _ _ _ _ state44_132 _ (by decide +kernel) (by decide +kernel) stateCount44_132
  · exact memoYes _ _ _ _ state44_133 _ (by decide +kernel) (by decide +kernel) stateCount44_133
theorem stateCount44_135 : walk tail44_10 state44_135 = (0:ℤ) := by
  apply (memoPair tail44_11 (4,5) state44_135 (0:ℤ) (0:ℤ) ?_ ?_).trans (by decide +kernel)
  · exact memoYes _ _ _ _ state44_131 _ (by decide +kernel) (by decide +kernel) stateCount44_131
  · exact memoYes _ _ _ _ state44_134 _ (by decide +kernel) (by decide +kernel) stateCount44_134
theorem stateCount44_136 : walk tail44_12 state44_136 = (0:ℤ) := by
  decide +kernel
theorem stateCount44_137 : walk tail44_12 state44_137 = (-1:ℤ) := by
  decide +kernel
theorem stateCount44_138 : walk tail44_11 state44_138 = (1:ℤ) := by
  apply (memoPair tail44_12 (1,5) state44_138 (0:ℤ) (-1:ℤ) ?_ ?_).trans (by decide +kernel)
  · exact memoYes _ _ _ _ state44_136 _ (by decide +kernel) (by decide +kernel) stateCount44_136
  · exact memoYes _ _ _ _ state44_137 _ (by decide +kernel) (by decide +kernel) stateCount44_137
theorem stateCount44_139 : walk tail44_11 state44_139 = (0:ℤ) := by
  decide +kernel

end D5PeelAT
