import Conjectures.ListEdgeColouring.Deg5FiveAndSixVertexAlonTarsiPeels.AT44Input
namespace D5PeelAT
open Finset MvPolynomial
theorem stateCount44_000 : walk tail44_11 state44_000 = (0:ℤ) := by
  decide +kernel
theorem stateCount44_001 : walk tail44_12 state44_001 = (-1:ℤ) := by
  decide +kernel
theorem stateCount44_002 : walk tail44_12 state44_002 = (-1:ℤ) := by
  decide +kernel
theorem stateCount44_003 : walk tail44_11 state44_003 = (0:ℤ) := by
  apply (memoPair tail44_12 (1,5) state44_003 (-1:ℤ) (-1:ℤ) ?_ ?_).trans (by decide +kernel)
  · exact memoYes _ _ _ _ state44_001 _ (by decide +kernel) (by decide +kernel) stateCount44_001
  · exact memoYes _ _ _ _ state44_002 _ (by decide +kernel) (by decide +kernel) stateCount44_002
theorem stateCount44_004 : walk tail44_10 state44_004 = (0:ℤ) := by
  apply (memoPair tail44_11 (4,5) state44_004 (0:ℤ) (0:ℤ) ?_ ?_).trans (by decide +kernel)
  · exact memoYes _ _ _ _ state44_000 _ (by decide +kernel) (by decide +kernel) stateCount44_000
  · exact memoYes _ _ _ _ state44_003 _ (by decide +kernel) (by decide +kernel) stateCount44_003
theorem stateCount44_005 : walk tail44_12 state44_005 = (1:ℤ) := by
  decide +kernel
theorem stateCount44_006 : walk tail44_12 state44_006 = (1:ℤ) := by
  decide +kernel
theorem stateCount44_007 : walk tail44_11 state44_007 = (0:ℤ) := by
  apply (memoPair tail44_12 (1,5) state44_007 (1:ℤ) (1:ℤ) ?_ ?_).trans (by decide +kernel)
  · exact memoYes _ _ _ _ state44_005 _ (by decide +kernel) (by decide +kernel) stateCount44_005
  · exact memoYes _ _ _ _ state44_006 _ (by decide +kernel) (by decide +kernel) stateCount44_006
theorem stateCount44_008 : walk tail44_11 state44_008 = (2:ℤ) := by
  decide +kernel
theorem stateCount44_009 : walk tail44_10 state44_009 = (-2:ℤ) := by
  apply (memoPair tail44_11 (4,5) state44_009 (0:ℤ) (2:ℤ) ?_ ?_).trans (by decide +kernel)
  · exact memoYes _ _ _ _ state44_007 _ (by decide +kernel) (by decide +kernel) stateCount44_007
  · exact memoYes _ _ _ _ state44_008 _ (by decide +kernel) (by decide +kernel) stateCount44_008

end D5PeelAT
