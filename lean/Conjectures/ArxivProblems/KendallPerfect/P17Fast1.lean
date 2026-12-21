import Conjectures.ArxivProblems.KendallPerfect.P17Fast0

noncomputable section
namespace Kendall.Profile.Case17
open Kendall.Weights
theorem okblock32 : block32.good fineTest = true := by decide +kernel
theorem okblock33 : block33.good fineTest = true := 
  glue (k:=16677178465050922) (z:=3131222620794) okblock31 okblock32 (by decide +kernel)
theorem okblock34 : block34.good fineTest = true := by decide +kernel
theorem okblock35 : block35.good fineTest = true := by decide +kernel
theorem okblock36 : block36.good fineTest = true := 
  glue (k:=16677179411015902) (z:=3573747537) okblock34 okblock35 (by decide +kernel)
theorem okblock37 : block37.good fineTest = true := 
  glue (k:=16677178707978508) (z:=39881470982071) okblock33 okblock36 (by decide +kernel)
theorem okblock38 : block38.good fineTest = true := by decide +kernel
theorem okblock39 : block39.good fineTest = true := by decide +kernel
theorem okblock40 : block40.good fineTest = true := 
  glue (k:=16677180367963996) (z:=2601787878637) okblock38 okblock39 (by decide +kernel)
theorem okblock41 : block41.good fineTest = true := by decide +kernel
theorem okblock42 : block42.good fineTest = true := by decide +kernel
theorem okblock43 : block43.good fineTest = true := 
  glue (k:=16677180605695270) (z:=1352765524591) okblock41 okblock42 (by decide +kernel)
theorem okblock44 : block44.good fineTest = true := 
  glue (k:=16677180447325852) (z:=11168703898) okblock40 okblock43 (by decide +kernel)
theorem okblock45 : block45.good fineTest = true := 
  glue (k:=16677180166725004) (z:=739516019) okblock37 okblock44 (by decide +kernel)
theorem okblock46 : block46.good fineTest = true := by decide +kernel
theorem okblock47 : block47.good fineTest = true := by decide +kernel
theorem okblock48 : block48.good fineTest = true := 
  glue (k:=16677180889484764) (z:=414848870417) okblock46 okblock47 (by decide +kernel)
theorem okblock49 : block49.good fineTest = true := by decide +kernel
theorem okblock50 : block50.good fineTest = true := by decide +kernel
theorem okblock51 : block51.good fineTest = true := 
  glue (k:=16677181209451612) (z:=6763978653133) okblock49 okblock50 (by decide +kernel)
theorem okblock52 : block52.good fineTest = true := 
  glue (k:=16677181143513562) (z:=30540016238) okblock48 okblock51 (by decide +kernel)
theorem okblock53 : block53.good fineTest = true := by decide +kernel
theorem okblock54 : block54.good fineTest = true := by decide +kernel
theorem okblock55 : block55.good fineTest = true := 
  glue (k:=16677181405520536) (z:=5379726354149) okblock53 okblock54 (by decide +kernel)
theorem okblock56 : block56.good fineTest = true := by decide +kernel
theorem okblock57 : block57.good fineTest = true := by decide +kernel
theorem okblock58 : block58.good fineTest = true := 
  glue (k:=16677181895325430) (z:=25212433842) okblock56 okblock57 (by decide +kernel)
theorem okblock59 : block59.good fineTest = true := 
  glue (k:=16677181534654300) (z:=14074971115322) okblock55 okblock58 (by decide +kernel)
theorem okblock60 : block60.good fineTest = true := 
  glue (k:=16677181277436694) (z:=167899770) okblock52 okblock59 (by decide +kernel)
theorem okblock61 : block61.good fineTest = true := 
  glue (k:=16677180766190452) (z:=24681568937141) okblock45 okblock60 (by decide +kernel)
theorem okblock62 : block62.good fineTest = true := 
  glue (k:=16677178280109454) (z:=2380417834785) okblock30 okblock61 (by decide +kernel)
theorem okblock63 : block63.good fineTest = true := by decide +kernel

end Kendall.Profile.Case17
