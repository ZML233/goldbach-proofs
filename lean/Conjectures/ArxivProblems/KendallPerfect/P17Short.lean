import Conjectures.ArxivProblems.KendallPerfect.P17Fast3
import Conjectures.ArxivProblems.KendallPerfect.P17Joint0
import Conjectures.ArxivProblems.KendallPerfect.P17Joint1
import Conjectures.ArxivProblems.KendallPerfect.P17Joint2
import Conjectures.ArxivProblems.KendallPerfect.P17Joint3
import Conjectures.ArxivProblems.KendallPerfect.P17Joint4
import Conjectures.ArxivProblems.KendallPerfect.P17Joint5
import Conjectures.ArxivProblems.KendallPerfect.P17Joint6

noncomputable section
namespace Kendall.Profile.Case17
open Pack
theorem globalBound : GridOK 16 875526273394790105088000000 value 0 55 :=
  (GridOK.combine (GridOK.combine blockOK0 (GridOK.combine blockOK1 blockOK2)) (GridOK.combine (GridOK.combine blockOK3 blockOK4) (GridOK.combine blockOK5 blockOK6)))

theorem eliminated {C : Finset (G 33)} (hc : Cover C) : False := by
  exact close_layer 16 55 bands fine (by decide) (by decide +kernel) (by decide +kernel)
    globalBound okblock126 (by decide +kernel) (by decide +kernel) hc

end Kendall.Profile.Case17
