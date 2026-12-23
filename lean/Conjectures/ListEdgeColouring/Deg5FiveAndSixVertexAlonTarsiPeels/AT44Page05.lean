import Conjectures.ListEdgeColouring.Deg5FiveAndSixVertexAlonTarsiPeels.AT44Page04
namespace D5PeelAT
open Finset MvPolynomial
theorem stateCount44_050 : walk tail44_14 state44_050 = (-1:ℤ) := by
  apply (memoPair tail44_15 (1,7) state44_050 (0:ℤ) (1:ℤ) ?_ ?_).trans (by decide +kernel)
  · exact memoYes _ _ _ _ state44_048 _ (by decide +kernel) (by decide +kernel) stateCount44_048
  · exact memoYes _ _ _ _ state44_049 _ (by decide +kernel) (by decide +kernel) stateCount44_049
theorem stateCount44_051 : walk tail44_14 state44_051 = (-1:ℤ) := by
  decide +kernel
theorem stateCount44_052 : walk tail44_13 state44_052 = (0:ℤ) := by
  apply (memoPair tail44_14 (2,7) state44_052 (-1:ℤ) (-1:ℤ) ?_ ?_).trans (by decide +kernel)
  · exact memoYes _ _ _ _ state44_050 _ (by decide +kernel) (by decide +kernel) stateCount44_050
  · exact memoYes _ _ _ _ state44_051 _ (by decide +kernel) (by decide +kernel) stateCount44_051
theorem stateCount44_053 : walk tail44_12 state44_053 = (0:ℤ) := by
  apply (memoPair tail44_13 (3,5) state44_053 (0:ℤ) (0:ℤ) ?_ ?_).trans (by decide +kernel)
  · exact memoYes _ _ _ _ state44_052 _ (by decide +kernel) (by decide +kernel) stateCount44_052
  · exact memoNo _ _ _ _ (by decide +kernel)
theorem stateCount44_054 : walk tail44_11 state44_054 = (0:ℤ) := by
  apply (memoPair tail44_12 (1,5) state44_054 (0:ℤ) (0:ℤ) ?_ ?_).trans (by decide +kernel)
  · exact memoYes _ _ _ _ state44_045 _ (by decide +kernel) (by decide +kernel) stateCount44_045
  · exact memoYes _ _ _ _ state44_053 _ (by decide +kernel) (by decide +kernel) stateCount44_053
theorem stateCount44_055 : walk tail44_10 state44_055 = (0:ℤ) := by
  apply (memoPair tail44_11 (4,5) state44_055 (0:ℤ) (0:ℤ) ?_ ?_).trans (by decide +kernel)
  · exact memoYes _ _ _ _ state44_037 _ (by decide +kernel) (by decide +kernel) stateCount44_037
  · exact memoYes _ _ _ _ state44_054 _ (by decide +kernel) (by decide +kernel) stateCount44_054
theorem stateCount44_056 : walk tail44_16 state44_056 = (0:ℤ) := by
  decide +kernel
theorem stateCount44_057 : walk tail44_16 state44_057 = (-1:ℤ) := by
  decide +kernel
theorem stateCount44_058 : walk tail44_15 state44_058 = (1:ℤ) := by
  apply (memoPair tail44_16 (6,7) state44_058 (0:ℤ) (-1:ℤ) ?_ ?_).trans (by decide +kernel)
  · exact memoYes _ _ _ _ state44_056 _ (by decide +kernel) (by decide +kernel) stateCount44_056
  · exact memoYes _ _ _ _ state44_057 _ (by decide +kernel) (by decide +kernel) stateCount44_057
theorem stateCount44_059 : walk tail44_15 state44_059 = (2:ℤ) := by
  decide +kernel

end D5PeelAT
