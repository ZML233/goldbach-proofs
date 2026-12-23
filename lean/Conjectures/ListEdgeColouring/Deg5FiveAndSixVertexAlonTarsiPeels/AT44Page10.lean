import Conjectures.ListEdgeColouring.Deg5FiveAndSixVertexAlonTarsiPeels.AT44Page09
namespace D5PeelAT
open Finset MvPolynomial
theorem stateCount44_100 : walk tail44_11 state44_100 = (0:ℤ) := by
  apply (memoPair tail44_12 (1,5) state44_100 (0:ℤ) (0:ℤ) ?_ ?_).trans (by decide +kernel)
  · exact memoYes _ _ _ _ state44_098 _ (by decide +kernel) (by decide +kernel) stateCount44_098
  · exact memoYes _ _ _ _ state44_099 _ (by decide +kernel) (by decide +kernel) stateCount44_099
theorem stateCount44_101 : walk tail44_16 state44_101 = (0:ℤ) := by
  apply (memoPair tail44_17 (0,7) state44_101 (0:ℤ) (0:ℤ) ?_ ?_).trans (by decide +kernel)
  · exact memoYes _ _ _ _ state44_073 _ (by decide +kernel) (by decide +kernel) stateCount44_073
  · exact memoNo _ _ _ _ (by decide +kernel)
theorem stateCount44_102 : walk tail44_15 state44_102 = (0:ℤ) := by
  apply (memoPair tail44_16 (6,7) state44_102 (0:ℤ) (0:ℤ) ?_ ?_).trans (by decide +kernel)
  · exact memoYes _ _ _ _ state44_101 _ (by decide +kernel) (by decide +kernel) stateCount44_101
  · exact memoNo _ _ _ _ (by decide +kernel)
theorem stateCount44_103 : walk tail44_14 state44_103 = (0:ℤ) := by
  apply (memoPair tail44_15 (1,7) state44_103 (0:ℤ) (0:ℤ) ?_ ?_).trans (by decide +kernel)
  · exact memoYes _ _ _ _ state44_102 _ (by decide +kernel) (by decide +kernel) stateCount44_102
  · exact memoNo _ _ _ _ (by decide +kernel)
theorem stateCount44_104 : walk tail44_13 state44_104 = (0:ℤ) := by
  apply (memoPair tail44_14 (2,7) state44_104 (0:ℤ) (0:ℤ) ?_ ?_).trans (by decide +kernel)
  · exact memoYes _ _ _ _ state44_103 _ (by decide +kernel) (by decide +kernel) stateCount44_103
  · exact memoNo _ _ _ _ (by decide +kernel)
theorem stateCount44_105 : walk tail44_12 state44_105 = (0:ℤ) := by
  apply (memoPair tail44_13 (3,5) state44_105 (0:ℤ) (0:ℤ) ?_ ?_).trans (by decide +kernel)
  · exact memoYes _ _ _ _ state44_104 _ (by decide +kernel) (by decide +kernel) stateCount44_104
  · exact memoNo _ _ _ _ (by decide +kernel)
theorem stateCount44_106 : walk tail44_11 state44_106 = (0:ℤ) := by
  apply (memoPair tail44_12 (1,5) state44_106 (0:ℤ) (0:ℤ) ?_ ?_).trans (by decide +kernel)
  · exact memoYes _ _ _ _ state44_105 _ (by decide +kernel) (by decide +kernel) stateCount44_105
  · exact memoNo _ _ _ _ (by decide +kernel)
theorem stateCount44_107 : walk tail44_10 state44_107 = (0:ℤ) := by
  apply (memoPair tail44_11 (4,5) state44_107 (0:ℤ) (0:ℤ) ?_ ?_).trans (by decide +kernel)
  · exact memoYes _ _ _ _ state44_100 _ (by decide +kernel) (by decide +kernel) stateCount44_100
  · exact memoYes _ _ _ _ state44_106 _ (by decide +kernel) (by decide +kernel) stateCount44_106
theorem stateCount44_108 : walk tail44_09 state44_108 = (-1:ℤ) := by
  apply (memoPair tail44_10 (2,5) state44_108 (-1:ℤ) (0:ℤ) ?_ ?_).trans (by decide +kernel)
  · exact memoYes _ _ _ _ state44_097 _ (by decide +kernel) (by decide +kernel) stateCount44_097
  · exact memoYes _ _ _ _ state44_107 _ (by decide +kernel) (by decide +kernel) stateCount44_107
theorem stateCount44_109 : walk tail44_08 state44_109 = (-1:ℤ) := by
  apply (memoPair tail44_09 (6,10) state44_109 (-1:ℤ) (0:ℤ) ?_ ?_).trans (by decide +kernel)
  · exact memoYes _ _ _ _ state44_108 _ (by decide +kernel) (by decide +kernel) stateCount44_108
  · exact memoNo _ _ _ _ (by decide +kernel)

end D5PeelAT
