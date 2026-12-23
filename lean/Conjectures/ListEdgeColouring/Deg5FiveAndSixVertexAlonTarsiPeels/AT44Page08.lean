import Conjectures.ListEdgeColouring.Deg5FiveAndSixVertexAlonTarsiPeels.AT44Page07
namespace D5PeelAT
open Finset MvPolynomial
theorem stateCount44_080 : walk tail44_13 state44_080 = (0:ℤ) := by
  apply (memoPair tail44_14 (2,7) state44_080 (-1:ℤ) (-1:ℤ) ?_ ?_).trans (by decide +kernel)
  · exact memoYes _ _ _ _ state44_078 _ (by decide +kernel) (by decide +kernel) stateCount44_078
  · exact memoYes _ _ _ _ state44_079 _ (by decide +kernel) (by decide +kernel) stateCount44_079
theorem stateCount44_081 : walk tail44_12 state44_081 = (0:ℤ) := by
  apply (memoPair tail44_13 (3,5) state44_081 (0:ℤ) (0:ℤ) ?_ ?_).trans (by decide +kernel)
  · exact memoYes _ _ _ _ state44_080 _ (by decide +kernel) (by decide +kernel) stateCount44_080
  · exact memoNo _ _ _ _ (by decide +kernel)
theorem stateCount44_082 : walk tail44_11 state44_082 = (0:ℤ) := by
  apply (memoPair tail44_12 (1,5) state44_082 (0:ℤ) (0:ℤ) ?_ ?_).trans (by decide +kernel)
  · exact memoYes _ _ _ _ state44_081 _ (by decide +kernel) (by decide +kernel) stateCount44_081
  · exact memoNo _ _ _ _ (by decide +kernel)
theorem stateCount44_083 : walk tail44_10 state44_083 = (0:ℤ) := by
  apply (memoPair tail44_11 (4,5) state44_083 (0:ℤ) (0:ℤ) ?_ ?_).trans (by decide +kernel)
  · exact memoYes _ _ _ _ state44_070 _ (by decide +kernel) (by decide +kernel) stateCount44_070
  · exact memoYes _ _ _ _ state44_082 _ (by decide +kernel) (by decide +kernel) stateCount44_082
theorem stateCount44_084 : walk tail44_09 state44_084 = (0:ℤ) := by
  apply (memoPair tail44_10 (2,5) state44_084 (0:ℤ) (0:ℤ) ?_ ?_).trans (by decide +kernel)
  · exact memoYes _ _ _ _ state44_055 _ (by decide +kernel) (by decide +kernel) stateCount44_055
  · exact memoYes _ _ _ _ state44_083 _ (by decide +kernel) (by decide +kernel) stateCount44_083
theorem stateCount44_085 : walk tail44_08 state44_085 = (0:ℤ) := by
  apply (memoPair tail44_09 (6,10) state44_085 (0:ℤ) (0:ℤ) ?_ ?_).trans (by decide +kernel)
  · exact memoYes _ _ _ _ state44_084 _ (by decide +kernel) (by decide +kernel) stateCount44_084
  · exact memoNo _ _ _ _ (by decide +kernel)
theorem stateCount44_086 : walk tail44_07 state44_086 = (0:ℤ) := by
  apply (memoPair tail44_08 (8,10) state44_086 (0:ℤ) (0:ℤ) ?_ ?_).trans (by decide +kernel)
  · exact memoYes _ _ _ _ state44_085 _ (by decide +kernel) (by decide +kernel) stateCount44_085
  · exact memoNo _ _ _ _ (by decide +kernel)
theorem stateCount44_087 : walk tail44_06 state44_087 = (-2:ℤ) := by
  apply (memoPair tail44_07 (7,10) state44_087 (-2:ℤ) (0:ℤ) ?_ ?_).trans (by decide +kernel)
  · exact memoYes _ _ _ _ state44_032 _ (by decide +kernel) (by decide +kernel) stateCount44_032
  · exact memoYes _ _ _ _ state44_086 _ (by decide +kernel) (by decide +kernel) stateCount44_086
theorem stateCount44_088 : walk tail44_05 state44_088 = (-2:ℤ) := by
  apply (memoPair tail44_06 (0,9) state44_088 (-2:ℤ) (0:ℤ) ?_ ?_).trans (by decide +kernel)
  · exact memoYes _ _ _ _ state44_087 _ (by decide +kernel) (by decide +kernel) stateCount44_087
  · exact memoNo _ _ _ _ (by decide +kernel)
theorem stateCount44_089 : walk tail44_04 state44_089 = (-2:ℤ) := by
  apply (memoPair tail44_05 (3,9) state44_089 (-2:ℤ) (0:ℤ) ?_ ?_).trans (by decide +kernel)
  · exact memoYes _ _ _ _ state44_088 _ (by decide +kernel) (by decide +kernel) stateCount44_088
  · exact memoNo _ _ _ _ (by decide +kernel)

end D5PeelAT
