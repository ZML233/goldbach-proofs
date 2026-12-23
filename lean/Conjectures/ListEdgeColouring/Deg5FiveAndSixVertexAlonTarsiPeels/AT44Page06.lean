import Conjectures.ListEdgeColouring.Deg5FiveAndSixVertexAlonTarsiPeels.AT44Page05
namespace D5PeelAT
open Finset MvPolynomial
theorem stateCount44_060 : walk tail44_14 state44_060 = (-1:ℤ) := by
  apply (memoPair tail44_15 (1,7) state44_060 (1:ℤ) (2:ℤ) ?_ ?_).trans (by decide +kernel)
  · exact memoYes _ _ _ _ state44_058 _ (by decide +kernel) (by decide +kernel) stateCount44_058
  · exact memoYes _ _ _ _ state44_059 _ (by decide +kernel) (by decide +kernel) stateCount44_059
theorem stateCount44_061 : walk tail44_14 state44_061 = (-1:ℤ) := by
  decide +kernel
theorem stateCount44_062 : walk tail44_13 state44_062 = (0:ℤ) := by
  apply (memoPair tail44_14 (2,7) state44_062 (-1:ℤ) (-1:ℤ) ?_ ?_).trans (by decide +kernel)
  · exact memoYes _ _ _ _ state44_060 _ (by decide +kernel) (by decide +kernel) stateCount44_060
  · exact memoYes _ _ _ _ state44_061 _ (by decide +kernel) (by decide +kernel) stateCount44_061
theorem stateCount44_063 : walk tail44_12 state44_063 = (0:ℤ) := by
  apply (memoPair tail44_13 (3,5) state44_063 (0:ℤ) (0:ℤ) ?_ ?_).trans (by decide +kernel)
  · exact memoNo _ _ _ _ (by decide +kernel)
  · exact memoYes _ _ _ _ state44_062 _ (by decide +kernel) (by decide +kernel) stateCount44_062
theorem stateCount44_064 : walk tail44_15 state44_064 = (-1:ℤ) := by
  decide +kernel
theorem stateCount44_065 : walk tail44_15 state44_065 = (-2:ℤ) := by
  decide +kernel
theorem stateCount44_066 : walk tail44_14 state44_066 = (1:ℤ) := by
  apply (memoPair tail44_15 (1,7) state44_066 (-1:ℤ) (-2:ℤ) ?_ ?_).trans (by decide +kernel)
  · exact memoYes _ _ _ _ state44_064 _ (by decide +kernel) (by decide +kernel) stateCount44_064
  · exact memoYes _ _ _ _ state44_065 _ (by decide +kernel) (by decide +kernel) stateCount44_065
theorem stateCount44_067 : walk tail44_14 state44_067 = (1:ℤ) := by
  decide +kernel
theorem stateCount44_068 : walk tail44_13 state44_068 = (0:ℤ) := by
  apply (memoPair tail44_14 (2,7) state44_068 (1:ℤ) (1:ℤ) ?_ ?_).trans (by decide +kernel)
  · exact memoYes _ _ _ _ state44_066 _ (by decide +kernel) (by decide +kernel) stateCount44_066
  · exact memoYes _ _ _ _ state44_067 _ (by decide +kernel) (by decide +kernel) stateCount44_067
theorem stateCount44_069 : walk tail44_12 state44_069 = (0:ℤ) := by
  apply (memoPair tail44_13 (3,5) state44_069 (0:ℤ) (0:ℤ) ?_ ?_).trans (by decide +kernel)
  · exact memoYes _ _ _ _ state44_068 _ (by decide +kernel) (by decide +kernel) stateCount44_068
  · exact memoNo _ _ _ _ (by decide +kernel)

end D5PeelAT
