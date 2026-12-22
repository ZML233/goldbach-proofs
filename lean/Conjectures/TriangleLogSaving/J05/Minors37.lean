import Conjectures.TriangleLogSaving.J05.CheckDefs

namespace JFive

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area906 : check 9 (fun i => checkAt (906+i)) = true := by decide +kernel

theorem bandOK37 (i : ℕ) (hl : 906 ≤ i) (hr : i < 915) : checkAt i = true := by
  by_cases h906 : i < 915
  · have e := checked area906 (by omega : i - 906 < 9)
    rwa [show 906+(i-906) = i by omega] at e
  omega

end JFive
