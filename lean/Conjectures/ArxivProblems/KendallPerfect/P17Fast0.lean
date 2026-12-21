import Conjectures.ArxivProblems.KendallPerfect.P17Fine1

noncomputable section
namespace Kendall.Profile.Case17
open Kendall.Weights
theorem okblock0 : block0.good fineTest = true := by decide +kernel
theorem okblock1 : block1.good fineTest = true := by decide +kernel
theorem okblock2 : block2.good fineTest = true := 
  glue (k:=16676334757822378) (z:=61381821947741) okblock0 okblock1 (by decide +kernel)
theorem okblock3 : block3.good fineTest = true := by decide +kernel
theorem okblock4 : block4.good fineTest = true := by decide +kernel
theorem okblock5 : block5.good fineTest = true := 
  glue (k:=16677087530181412) (z:=16690038480) okblock3 okblock4 (by decide +kernel)
theorem okblock6 : block6.good fineTest = true := 
  glue (k:=16676899637090098) (z:=40294854846520) okblock2 okblock5 (by decide +kernel)
theorem okblock7 : block7.good fineTest = true := by decide +kernel
theorem okblock8 : block8.good fineTest = true := by decide +kernel
theorem okblock9 : block9.good fineTest = true := 
  glue (k:=16677150161566144) (z:=41545516242792) okblock7 okblock8 (by decide +kernel)
theorem okblock10 : block10.good fineTest = true := by decide +kernel
theorem okblock11 : block11.good fineTest = true := by decide +kernel
theorem okblock12 : block12.good fineTest = true := 
  glue (k:=16677151424269960) (z:=74352617328422) okblock10 okblock11 (by decide +kernel)
theorem okblock13 : block13.good fineTest = true := 
  glue (k:=16677150413469178) (z:=2225911486494) okblock9 okblock12 (by decide +kernel)
theorem okblock14 : block14.good fineTest = true := 
  glue (k:=16677088678093972) (z:=13158876041583) okblock6 okblock13 (by decide +kernel)
theorem okblock15 : block15.good fineTest = true := by decide +kernel
theorem okblock16 : block16.good fineTest = true := by decide +kernel
theorem okblock17 : block17.good fineTest = true := 
  glue (k:=16677171092901370) (z:=8025036700209) okblock15 okblock16 (by decide +kernel)
theorem okblock18 : block18.good fineTest = true := by decide +kernel
theorem okblock19 : block19.good fineTest = true := by decide +kernel
theorem okblock20 : block20.good fineTest = true := 
  glue (k:=16677171576630778) (z:=81524483718662) okblock18 okblock19 (by decide +kernel)
theorem okblock21 : block21.good fineTest = true := 
  glue (k:=16677171307603534) (z:=43810550372672) okblock17 okblock20 (by decide +kernel)
theorem okblock22 : block22.good fineTest = true := by decide +kernel
theorem okblock23 : block23.good fineTest = true := by decide +kernel
theorem okblock24 : block24.good fineTest = true := 
  glue (k:=16677177057913252) (z:=32477658008826) okblock22 okblock23 (by decide +kernel)
theorem okblock25 : block25.good fineTest = true := by decide +kernel
theorem okblock26 : block26.good fineTest = true := by decide +kernel
theorem okblock27 : block27.good fineTest = true := 
  glue (k:=16677178108985452) (z:=57994437023006) okblock25 okblock26 (by decide +kernel)
theorem okblock28 : block28.good fineTest = true := 
  glue (k:=16677177861452044) (z:=77844502729166) okblock24 okblock27 (by decide +kernel)
theorem okblock29 : block29.good fineTest = true := 
  glue (k:=16677172381114354) (z:=1313916972222) okblock21 okblock28 (by decide +kernel)
theorem okblock30 : block30.good fineTest = true := 
  glue (k:=16677170068283122) (z:=7800557555595) okblock14 okblock29 (by decide +kernel)
theorem okblock31 : block31.good fineTest = true := by decide +kernel

end Kendall.Profile.Case17
