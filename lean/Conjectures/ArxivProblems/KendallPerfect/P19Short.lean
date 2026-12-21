import Conjectures.ArxivProblems.KendallPerfect.P19Fast0
import Conjectures.ArxivProblems.KendallPerfect.P19Joint0
import Conjectures.ArxivProblems.KendallPerfect.P19Joint1
import Conjectures.ArxivProblems.KendallPerfect.P19Joint2
import Conjectures.ArxivProblems.KendallPerfect.P19Joint3
import Conjectures.ArxivProblems.KendallPerfect.P19Joint4
import Conjectures.ArxivProblems.KendallPerfect.P19Joint5
import Conjectures.ArxivProblems.KendallPerfect.P19Joint6

noncomputable section
namespace Kendall.Profile.Case19
open Pack
theorem globalBound : GridOK 18 81980778135594566280019968000000 value 0 56 :=
  (GridOK.combine (GridOK.combine blockOK0 (GridOK.combine blockOK1 blockOK2)) (GridOK.combine (GridOK.combine blockOK3 blockOK4) (GridOK.combine blockOK5 blockOK6)))

theorem eliminated {C : Finset (G 37)} (hc : Cover C) : False := by
  exact close_layer 18 56 bands fine (by decide) (by decide +kernel) (by decide +kernel)
    globalBound okblock14 (by decide +kernel) (by decide +kernel) hc

end Kendall.Profile.Case19
