import Conjectures.TriangleLogSaving.J05.CheckDefs

namespace JFive

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area71 : check 1 (fun i => checkAt (71+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area72 : check 1 (fun i => checkAt (72+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area73 : check 1 (fun i => checkAt (73+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area74 : check 1 (fun i => checkAt (74+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area75 : check 1 (fun i => checkAt (75+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area76 : check 1 (fun i => checkAt (76+i)) = true := by decide +kernel

theorem bandOK15 (i : ℕ) (hl : 71 ≤ i) (hr : i < 77) : checkAt i = true := by
  by_cases h71 : i < 72
  · have e := checked area71 (by omega : i - 71 < 1)
    rwa [show 71+(i-71) = i by omega] at e
  by_cases h72 : i < 73
  · have e := checked area72 (by omega : i - 72 < 1)
    rwa [show 72+(i-72) = i by omega] at e
  by_cases h73 : i < 74
  · have e := checked area73 (by omega : i - 73 < 1)
    rwa [show 73+(i-73) = i by omega] at e
  by_cases h74 : i < 75
  · have e := checked area74 (by omega : i - 74 < 1)
    rwa [show 74+(i-74) = i by omega] at e
  by_cases h75 : i < 76
  · have e := checked area75 (by omega : i - 75 < 1)
    rwa [show 75+(i-75) = i by omega] at e
  by_cases h76 : i < 77
  · have e := checked area76 (by omega : i - 76 < 1)
    rwa [show 76+(i-76) = i by omega] at e
  omega

end JFive
