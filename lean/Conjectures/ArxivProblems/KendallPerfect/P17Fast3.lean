import Conjectures.ArxivProblems.KendallPerfect.P17Fast2

noncomputable section
namespace Kendall.Profile.Case17
open Kendall.Weights
theorem okblock96 : block96.good fineTest = true := 
  glue (k:=16677192525916900) (z:=9229302) okblock94 okblock95 (by decide +kernel)
theorem okblock97 : block97.good fineTest = true := by decide +kernel
theorem okblock98 : block98.good fineTest = true := by decide +kernel
theorem okblock99 : block99.good fineTest = true := 
  glue (k:=16677211798093324) (z:=127349913710588) okblock97 okblock98 (by decide +kernel)
theorem okblock100 : block100.good fineTest = true := 
  glue (k:=16677195582411238) (z:=3321451586802) okblock96 okblock99 (by decide +kernel)
theorem okblock101 : block101.good fineTest = true := by decide +kernel
theorem okblock102 : block102.good fineTest = true := by decide +kernel
theorem okblock103 : block103.good fineTest = true := 
  glue (k:=16677212930102020) (z:=5470119274812) okblock101 okblock102 (by decide +kernel)
theorem okblock104 : block104.good fineTest = true := by decide +kernel
theorem okblock105 : block105.good fineTest = true := by decide +kernel
theorem okblock106 : block106.good fineTest = true := 
  glue (k:=16677244449828364) (z:=26244557749526) okblock104 okblock105 (by decide +kernel)
theorem okblock107 : block107.good fineTest = true := 
  glue (k:=16677213724035508) (z:=32466446021760) okblock103 okblock106 (by decide +kernel)
theorem okblock108 : block108.good fineTest = true := 
  glue (k:=16677212643202612) (z:=77417521115412) okblock100 okblock107 (by decide +kernel)
theorem okblock109 : block109.good fineTest = true := by decide +kernel
theorem okblock110 : block110.good fineTest = true := by decide +kernel
theorem okblock111 : block111.good fineTest = true := 
  glue (k:=16677275735287642) (z:=36177609677393) okblock109 okblock110 (by decide +kernel)
theorem okblock112 : block112.good fineTest = true := by decide +kernel
theorem okblock113 : block113.good fineTest = true := by decide +kernel
theorem okblock114 : block114.good fineTest = true := 
  glue (k:=16677463685184094) (z:=65252868292771) okblock112 okblock113 (by decide +kernel)
theorem okblock115 : block115.good fineTest = true := 
  glue (k:=16677276954885688) (z:=31712230919) okblock111 okblock114 (by decide +kernel)
theorem okblock116 : block116.good fineTest = true := by decide +kernel
theorem okblock117 : block117.good fineTest = true := by decide +kernel
theorem okblock118 : block118.good fineTest = true := 
  glue (k:=16678028560200286) (z:=10881064496988) okblock116 okblock117 (by decide +kernel)
theorem okblock119 : block119.good fineTest = true := by decide +kernel
theorem okblock120 : block120.good fineTest = true := by decide +kernel
theorem okblock121 : block121.good fineTest = true := 
  glue (k:=16679734004324740) (z:=14091933912533) okblock119 okblock120 (by decide +kernel)
theorem okblock122 : block122.good fineTest = true := 
  glue (k:=16678030100316304) (z:=937138265521) okblock118 okblock121 (by decide +kernel)
theorem okblock123 : block123.good fineTest = true := 
  glue (k:=16677464198556100) (z:=25489375991) okblock115 okblock122 (by decide +kernel)
theorem okblock124 : block124.good fineTest = true := 
  glue (k:=16677275328676228) (z:=1337905315025) okblock108 okblock123 (by decide +kernel)
theorem okblock125 : block125.good fineTest = true := 
  glue (k:=16677192052409530) (z:=36171266940163) okblock93 okblock124 (by decide +kernel)
theorem okblock126 : block126.good fineTest = true := 
  glue (k:=16677181965121348) (z:=58637) okblock62 okblock125 (by decide +kernel)

end Kendall.Profile.Case17
