import Conjectures.ArxivProblems.KendallPerfect.P19Fine0

noncomputable section
namespace Kendall.Profile.Case19
open Kendall.Weights
theorem okblock0 : block0.good fineTest = true := by decide +kernel
theorem okblock1 : block1.good fineTest = true := by decide +kernel
theorem okblock2 : block2.good fineTest = true := 
  glue (k:=1350851690876408266) (z:=10562645013) okblock0 okblock1 (by decide +kernel)
theorem okblock3 : block3.good fineTest = true := by decide +kernel
theorem okblock4 : block4.good fineTest = true := by decide +kernel
theorem okblock5 : block5.good fineTest = true := 
  glue (k:=1350851716704795160) (z:=1009869291) okblock3 okblock4 (by decide +kernel)
theorem okblock6 : block6.good fineTest = true := 
  glue (k:=1350851713098082240) (z:=2598178325) okblock2 okblock5 (by decide +kernel)
theorem okblock7 : block7.good fineTest = true := by decide +kernel
theorem okblock8 : block8.good fineTest = true := by decide +kernel
theorem okblock9 : block9.good fineTest = true := 
  glue (k:=1350851728757522746) (z:=5321601) okblock7 okblock8 (by decide +kernel)
theorem okblock10 : block10.good fineTest = true := by decide +kernel
theorem okblock11 : block11.good fineTest = true := by decide +kernel
theorem okblock12 : block12.good fineTest = true := 
  glue (k:=1350851815109245072) (z:=18531874) okblock10 okblock11 (by decide +kernel)
theorem okblock13 : block13.good fineTest = true := 
  glue (k:=1350851749639965400) (z:=2356040912) okblock9 okblock12 (by decide +kernel)
theorem okblock14 : block14.good fineTest = true := 
  glue (k:=1350851721755256130) (z:=2899450) okblock6 okblock13 (by decide +kernel)

end Kendall.Profile.Case19
