import Conjectures.ArxivProblems.KendallPerfect.P17Fast1

noncomputable section
namespace Kendall.Profile.Case17
open Kendall.Weights
theorem okblock64 : block64.good fineTest = true := by decide +kernel
theorem okblock65 : block65.good fineTest = true := 
  glue (k:=16677182325556444) (z:=69630537208107) okblock63 okblock64 (by decide +kernel)
theorem okblock66 : block66.good fineTest = true := by decide +kernel
theorem okblock67 : block67.good fineTest = true := by decide +kernel
theorem okblock68 : block68.good fineTest = true := 
  glue (k:=16677182582301496) (z:=235126815492) okblock66 okblock67 (by decide +kernel)
theorem okblock69 : block69.good fineTest = true := 
  glue (k:=16677182419562452) (z:=13158876041583) okblock65 okblock68 (by decide +kernel)
theorem okblock70 : block70.good fineTest = true := by decide +kernel
theorem okblock71 : block71.good fineTest = true := by decide +kernel
theorem okblock72 : block72.good fineTest = true := 
  glue (k:=16677183070006870) (z:=6708064348287) okblock70 okblock71 (by decide +kernel)
theorem okblock73 : block73.good fineTest = true := by decide +kernel
theorem okblock74 : block74.good fineTest = true := by decide +kernel
theorem okblock75 : block75.good fineTest = true := 
  glue (k:=16677184132337746) (z:=2877260823590) okblock73 okblock74 (by decide +kernel)
theorem okblock76 : block76.good fineTest = true := 
  glue (k:=16677183897440824) (z:=73134659296) okblock72 okblock75 (by decide +kernel)
theorem okblock77 : block77.good fineTest = true := 
  glue (k:=16677182711277634) (z:=147420256984) okblock69 okblock76 (by decide +kernel)
theorem okblock78 : block78.good fineTest = true := by decide +kernel
theorem okblock79 : block79.good fineTest = true := by decide +kernel
theorem okblock80 : block80.good fineTest = true := 
  glue (k:=16677184906824430) (z:=2077519094001) okblock78 okblock79 (by decide +kernel)
theorem okblock81 : block81.good fineTest = true := by decide +kernel
theorem okblock82 : block82.good fineTest = true := by decide +kernel
theorem okblock83 : block83.good fineTest = true := 
  glue (k:=16677185509360426) (z:=183531989310) okblock81 okblock82 (by decide +kernel)
theorem okblock84 : block84.good fineTest = true := 
  glue (k:=16677185078853850) (z:=1236621502406) okblock80 okblock83 (by decide +kernel)
theorem okblock85 : block85.good fineTest = true := by decide +kernel
theorem okblock86 : block86.good fineTest = true := by decide +kernel
theorem okblock87 : block87.good fineTest = true := 
  glue (k:=16677190864632334) (z:=3399098544414) okblock85 okblock86 (by decide +kernel)
theorem okblock88 : block88.good fineTest = true := by decide +kernel
theorem okblock89 : block89.good fineTest = true := by decide +kernel
theorem okblock90 : block90.good fineTest = true := 
  glue (k:=16677191795716966) (z:=110179705908) okblock88 okblock89 (by decide +kernel)
theorem okblock91 : block91.good fineTest = true := 
  glue (k:=16677191604398206) (z:=41403169796783) okblock87 okblock90 (by decide +kernel)
theorem okblock92 : block92.good fineTest = true := 
  glue (k:=16677188530543462) (z:=103688964347059) okblock84 okblock91 (by decide +kernel)
theorem okblock93 : block93.good fineTest = true := 
  glue (k:=16677184737117604) (z:=2610416262493) okblock77 okblock92 (by decide +kernel)
theorem okblock94 : block94.good fineTest = true := by decide +kernel
theorem okblock95 : block95.good fineTest = true := by decide +kernel

end Kendall.Profile.Case17
