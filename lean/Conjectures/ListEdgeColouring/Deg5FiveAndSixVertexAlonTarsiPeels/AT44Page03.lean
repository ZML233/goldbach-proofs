import Conjectures.ListEdgeColouring.Deg5FiveAndSixVertexAlonTarsiPeels.AT44Page02
namespace D5PeelAT
open Finset MvPolynomial
theorem stateCount44_030 : walk tail44_09 state44_030 = (0:ℤ) := by
  apply (memoPair tail44_10 (2,5) state44_030 (1:ℤ) (1:ℤ) ?_ ?_).trans (by decide +kernel)
  · exact memoYes _ _ _ _ state44_016 _ (by decide +kernel) (by decide +kernel) stateCount44_016
  · exact memoYes _ _ _ _ state44_029 _ (by decide +kernel) (by decide +kernel) stateCount44_029
theorem stateCount44_031 : walk tail44_08 state44_031 = (0:ℤ) := by
  apply (memoPair tail44_09 (6,10) state44_031 (0:ℤ) (0:ℤ) ?_ ?_).trans (by decide +kernel)
  · exact memoYes _ _ _ _ state44_030 _ (by decide +kernel) (by decide +kernel) stateCount44_030
  · exact memoNo _ _ _ _ (by decide +kernel)
theorem stateCount44_032 : walk tail44_07 state44_032 = (-2:ℤ) := by
  apply (memoPair tail44_08 (8,10) state44_032 (-2:ℤ) (0:ℤ) ?_ ?_).trans (by decide +kernel)
  · exact memoYes _ _ _ _ state44_011 _ (by decide +kernel) (by decide +kernel) stateCount44_011
  · exact memoYes _ _ _ _ state44_031 _ (by decide +kernel) (by decide +kernel) stateCount44_031
theorem stateCount44_033 : walk tail44_14 state44_033 = (2:ℤ) := by
  decide +kernel
theorem stateCount44_034 : walk tail44_14 state44_034 = (2:ℤ) := by
  decide +kernel
theorem stateCount44_035 : walk tail44_13 state44_035 = (0:ℤ) := by
  apply (memoPair tail44_14 (2,7) state44_035 (2:ℤ) (2:ℤ) ?_ ?_).trans (by decide +kernel)
  · exact memoYes _ _ _ _ state44_033 _ (by decide +kernel) (by decide +kernel) stateCount44_033
  · exact memoYes _ _ _ _ state44_034 _ (by decide +kernel) (by decide +kernel) stateCount44_034
theorem stateCount44_036 : walk tail44_12 state44_036 = (0:ℤ) := by
  apply (memoPair tail44_13 (3,5) state44_036 (0:ℤ) (0:ℤ) ?_ ?_).trans (by decide +kernel)
  · exact memoNo _ _ _ _ (by decide +kernel)
  · exact memoYes _ _ _ _ state44_035 _ (by decide +kernel) (by decide +kernel) stateCount44_035
theorem stateCount44_037 : walk tail44_11 state44_037 = (0:ℤ) := by
  apply (memoPair tail44_12 (1,5) state44_037 (0:ℤ) (0:ℤ) ?_ ?_).trans (by decide +kernel)
  · exact memoNo _ _ _ _ (by decide +kernel)
  · exact memoYes _ _ _ _ state44_036 _ (by decide +kernel) (by decide +kernel) stateCount44_036
theorem stateCount44_038 : walk tail44_16 state44_038 = (1:ℤ) := by
  decide +kernel
theorem stateCount44_039 : walk tail44_16 state44_039 = (1:ℤ) := by
  decide +kernel

end D5PeelAT
