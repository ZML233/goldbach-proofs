import Conjectures.TriangleLogSaving.J05.CheckDefs

namespace JFive

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area24 : check 1 (fun i => checkAt (24+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area25 : check 1 (fun i => checkAt (25+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area26 : check 1 (fun i => checkAt (26+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area27 : check 1 (fun i => checkAt (27+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area28 : check 1 (fun i => checkAt (28+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area29 : check 1 (fun i => checkAt (29+i)) = true := by decide +kernel

theorem bandOK6 (i : ℕ) (hl : 24 ≤ i) (hr : i < 30) : checkAt i = true := by
  by_cases h24 : i < 25
  · have e := checked area24 (by omega : i - 24 < 1)
    rwa [show 24+(i-24) = i by omega] at e
  by_cases h25 : i < 26
  · have e := checked area25 (by omega : i - 25 < 1)
    rwa [show 25+(i-25) = i by omega] at e
  by_cases h26 : i < 27
  · have e := checked area26 (by omega : i - 26 < 1)
    rwa [show 26+(i-26) = i by omega] at e
  by_cases h27 : i < 28
  · have e := checked area27 (by omega : i - 27 < 1)
    rwa [show 27+(i-27) = i by omega] at e
  by_cases h28 : i < 29
  · have e := checked area28 (by omega : i - 28 < 1)
    rwa [show 28+(i-28) = i by omega] at e
  by_cases h29 : i < 30
  · have e := checked area29 (by omega : i - 29 < 1)
    rwa [show 29+(i-29) = i by omega] at e
  omega

end JFive
