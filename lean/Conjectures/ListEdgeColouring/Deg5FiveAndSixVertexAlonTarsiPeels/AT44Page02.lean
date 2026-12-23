import Conjectures.ListEdgeColouring.Deg5FiveAndSixVertexAlonTarsiPeels.AT44Page01
namespace D5PeelAT
open Finset MvPolynomial
theorem stateCount44_020 : walk tail44_18 state44_020 = (0:ℤ) := by
  decide +kernel
theorem stateCount44_021 : walk tail44_18 state44_021 = (0:ℤ) := by
  decide +kernel
theorem stateCount44_022 : walk tail44_17 state44_022 = (0:ℤ) := by
  apply (memoPair tail44_18 (2,4) state44_022 (0:ℤ) (0:ℤ) ?_ ?_).trans (by decide +kernel)
  · exact memoYes _ _ _ _ state44_020 _ (by decide +kernel) (by decide +kernel) stateCount44_020
  · exact memoYes _ _ _ _ state44_021 _ (by decide +kernel) (by decide +kernel) stateCount44_021
theorem stateCount44_023 : walk tail44_16 state44_023 = (0:ℤ) := by
  apply (memoPair tail44_17 (0,7) state44_023 (0:ℤ) (0:ℤ) ?_ ?_).trans (by decide +kernel)
  · exact memoYes _ _ _ _ state44_022 _ (by decide +kernel) (by decide +kernel) stateCount44_022
  · exact memoNo _ _ _ _ (by decide +kernel)
theorem stateCount44_024 : walk tail44_15 state44_024 = (0:ℤ) := by
  apply (memoPair tail44_16 (6,7) state44_024 (0:ℤ) (0:ℤ) ?_ ?_).trans (by decide +kernel)
  · exact memoYes _ _ _ _ state44_023 _ (by decide +kernel) (by decide +kernel) stateCount44_023
  · exact memoNo _ _ _ _ (by decide +kernel)
theorem stateCount44_025 : walk tail44_14 state44_025 = (0:ℤ) := by
  apply (memoPair tail44_15 (1,7) state44_025 (0:ℤ) (0:ℤ) ?_ ?_).trans (by decide +kernel)
  · exact memoYes _ _ _ _ state44_024 _ (by decide +kernel) (by decide +kernel) stateCount44_024
  · exact memoNo _ _ _ _ (by decide +kernel)
theorem stateCount44_026 : walk tail44_13 state44_026 = (0:ℤ) := by
  apply (memoPair tail44_14 (2,7) state44_026 (0:ℤ) (0:ℤ) ?_ ?_).trans (by decide +kernel)
  · exact memoYes _ _ _ _ state44_025 _ (by decide +kernel) (by decide +kernel) stateCount44_025
  · exact memoNo _ _ _ _ (by decide +kernel)
theorem stateCount44_027 : walk tail44_12 state44_027 = (0:ℤ) := by
  apply (memoPair tail44_13 (3,5) state44_027 (0:ℤ) (0:ℤ) ?_ ?_).trans (by decide +kernel)
  · exact memoYes _ _ _ _ state44_026 _ (by decide +kernel) (by decide +kernel) stateCount44_026
  · exact memoNo _ _ _ _ (by decide +kernel)
theorem stateCount44_028 : walk tail44_11 state44_028 = (0:ℤ) := by
  apply (memoPair tail44_12 (1,5) state44_028 (0:ℤ) (0:ℤ) ?_ ?_).trans (by decide +kernel)
  · exact memoYes _ _ _ _ state44_027 _ (by decide +kernel) (by decide +kernel) stateCount44_027
  · exact memoNo _ _ _ _ (by decide +kernel)
theorem stateCount44_029 : walk tail44_10 state44_029 = (1:ℤ) := by
  apply (memoPair tail44_11 (4,5) state44_029 (1:ℤ) (0:ℤ) ?_ ?_).trans (by decide +kernel)
  · exact memoYes _ _ _ _ state44_019 _ (by decide +kernel) (by decide +kernel) stateCount44_019
  · exact memoYes _ _ _ _ state44_028 _ (by decide +kernel) (by decide +kernel) stateCount44_028

end D5PeelAT
