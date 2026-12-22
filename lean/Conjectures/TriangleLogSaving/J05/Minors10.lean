import Conjectures.TriangleLogSaving.J05.CheckDefs

namespace JFive

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area46 : check 1 (fun i => checkAt (46+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area47 : check 1 (fun i => checkAt (47+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area48 : check 1 (fun i => checkAt (48+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area49 : check 1 (fun i => checkAt (49+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area50 : check 1 (fun i => checkAt (50+i)) = true := by decide +kernel

theorem bandOK10 (i : ℕ) (hl : 46 ≤ i) (hr : i < 51) : checkAt i = true := by
  by_cases h46 : i < 47
  · have e := checked area46 (by omega : i - 46 < 1)
    rwa [show 46+(i-46) = i by omega] at e
  by_cases h47 : i < 48
  · have e := checked area47 (by omega : i - 47 < 1)
    rwa [show 47+(i-47) = i by omega] at e
  by_cases h48 : i < 49
  · have e := checked area48 (by omega : i - 48 < 1)
    rwa [show 48+(i-48) = i by omega] at e
  by_cases h49 : i < 50
  · have e := checked area49 (by omega : i - 49 < 1)
    rwa [show 49+(i-49) = i by omega] at e
  by_cases h50 : i < 51
  · have e := checked area50 (by omega : i - 50 < 1)
    rwa [show 50+(i-50) = i by omega] at e
  omega

end JFive
