import Conjectures.Goldbach.DswStepCellSumFive.Grid
namespace FiveGrid
open Finset
-- The translated hinge is integral after clearing the fixed scale.
theorem correct : allOk 2540 295 = true := by decide +kernel
-- Each chunk is checked by kernel reduction of natural numbers.
theorem seg0 : acc tally 2540 20 = 20498859763373980 := by decide +kernel
theorem seg1 : acc tally 2560 20 = 121408878626130202 := by decide +kernel
theorem seg2 : acc tally 2580 20 = 266640755891743412 := by decide +kernel
theorem seg3 : acc tally 2600 20 = 387165147175326826 := by decide +kernel
theorem seg4 : acc tally 2620 20 = 271151340264039234 := by decide +kernel
theorem seg5 : acc tally 2640 20 = 98958820300700286 := by decide +kernel
theorem seg6 : acc tally 2660 20 = 117511392999567502 := by decide +kernel
theorem seg7 : acc tally 2680 20 = 576274715118984339 := by decide +kernel
theorem seg8 : acc tally 2700 20 = 5744349858859648279 := by decide +kernel
theorem seg9 : acc tally 2720 20 = 2854674303619704529 := by decide +kernel
theorem seg10 : acc tally 2740 20 = 683837621990762580 := by decide +kernel
theorem seg11 : acc tally 2760 20 = 1712188977881851218 := by decide +kernel
theorem seg12 : acc tally 2780 20 = 3234441871704062757 := by decide +kernel
theorem seg13 : acc tally 2800 20 = 3428155989041061014 := by decide +kernel
theorem seg14 : acc tally 2820 15 = 1071872435858971865 := by decide +kernel
end FiveGrid
