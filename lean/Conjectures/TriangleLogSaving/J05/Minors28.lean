import Conjectures.TriangleLogSaving.J05.CheckDefs

namespace JFive

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area186 : check 20 (fun i => checkAt (186+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area206 : check 20 (fun i => checkAt (206+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area226 : check 20 (fun i => checkAt (226+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area246 : check 20 (fun i => checkAt (246+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area266 : check 20 (fun i => checkAt (266+i)) = true := by decide +kernel

theorem bandOK28 (i : ℕ) (hl : 186 ≤ i) (hr : i < 286) : checkAt i = true := by
  by_cases h186 : i < 206
  · have e := checked area186 (by omega : i - 186 < 20)
    rwa [show 186+(i-186) = i by omega] at e
  by_cases h206 : i < 226
  · have e := checked area206 (by omega : i - 206 < 20)
    rwa [show 206+(i-206) = i by omega] at e
  by_cases h226 : i < 246
  · have e := checked area226 (by omega : i - 226 < 20)
    rwa [show 226+(i-226) = i by omega] at e
  by_cases h246 : i < 266
  · have e := checked area246 (by omega : i - 246 < 20)
    rwa [show 246+(i-246) = i by omega] at e
  by_cases h266 : i < 286
  · have e := checked area266 (by omega : i - 266 < 20)
    rwa [show 266+(i-266) = i by omega] at e
  omega

end JFive
