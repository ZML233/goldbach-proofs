import Conjectures.ListEdgeColouring.Deg5FiveAndSixVertexAlonTarsiPeels.AT44Page00
namespace D5PeelAT
open Finset MvPolynomial
theorem stateCount44_010 : walk tail44_09 state44_010 = (2:ℤ) := by
  apply (memoPair tail44_10 (2,5) state44_010 (0:ℤ) (-2:ℤ) ?_ ?_).trans (by decide +kernel)
  · exact memoYes _ _ _ _ state44_004 _ (by decide +kernel) (by decide +kernel) stateCount44_004
  · exact memoYes _ _ _ _ state44_009 _ (by decide +kernel) (by decide +kernel) stateCount44_009
theorem stateCount44_011 : walk tail44_08 state44_011 = (-2:ℤ) := by
  apply (memoPair tail44_09 (6,10) state44_011 (0:ℤ) (2:ℤ) ?_ ?_).trans (by decide +kernel)
  · exact memoNo _ _ _ _ (by decide +kernel)
  · exact memoYes _ _ _ _ state44_010 _ (by decide +kernel) (by decide +kernel) stateCount44_010
theorem stateCount44_012 : walk tail44_11 state44_012 = (0:ℤ) := by
  decide +kernel
theorem stateCount44_013 : walk tail44_12 state44_013 = (-1:ℤ) := by
  decide +kernel
theorem stateCount44_014 : walk tail44_12 state44_014 = (0:ℤ) := by
  decide +kernel
theorem stateCount44_015 : walk tail44_11 state44_015 = (-1:ℤ) := by
  apply (memoPair tail44_12 (1,5) state44_015 (-1:ℤ) (0:ℤ) ?_ ?_).trans (by decide +kernel)
  · exact memoYes _ _ _ _ state44_013 _ (by decide +kernel) (by decide +kernel) stateCount44_013
  · exact memoYes _ _ _ _ state44_014 _ (by decide +kernel) (by decide +kernel) stateCount44_014
theorem stateCount44_016 : walk tail44_10 state44_016 = (1:ℤ) := by
  apply (memoPair tail44_11 (4,5) state44_016 (0:ℤ) (-1:ℤ) ?_ ?_).trans (by decide +kernel)
  · exact memoYes _ _ _ _ state44_012 _ (by decide +kernel) (by decide +kernel) stateCount44_012
  · exact memoYes _ _ _ _ state44_015 _ (by decide +kernel) (by decide +kernel) stateCount44_015
theorem stateCount44_017 : walk tail44_12 state44_017 = (0:ℤ) := by
  decide +kernel
theorem stateCount44_018 : walk tail44_12 state44_018 = (-1:ℤ) := by
  decide +kernel
theorem stateCount44_019 : walk tail44_11 state44_019 = (1:ℤ) := by
  apply (memoPair tail44_12 (1,5) state44_019 (0:ℤ) (-1:ℤ) ?_ ?_).trans (by decide +kernel)
  · exact memoYes _ _ _ _ state44_017 _ (by decide +kernel) (by decide +kernel) stateCount44_017
  · exact memoYes _ _ _ _ state44_018 _ (by decide +kernel) (by decide +kernel) stateCount44_018

end D5PeelAT
