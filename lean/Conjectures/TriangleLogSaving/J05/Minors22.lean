import Conjectures.TriangleLogSaving.J05.CheckDefs

namespace JFive

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area119 : check 1 (fun i => checkAt (119+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area120 : check 1 (fun i => checkAt (120+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area121 : check 2 (fun i => checkAt (121+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area123 : check 2 (fun i => checkAt (123+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area125 : check 1 (fun i => checkAt (125+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area126 : check 1 (fun i => checkAt (126+i)) = true := by decide +kernel

theorem bandOK22 (i : ℕ) (hl : 119 ≤ i) (hr : i < 127) : checkAt i = true := by
  by_cases h119 : i < 120
  · have e := checked area119 (by omega : i - 119 < 1)
    rwa [show 119+(i-119) = i by omega] at e
  by_cases h120 : i < 121
  · have e := checked area120 (by omega : i - 120 < 1)
    rwa [show 120+(i-120) = i by omega] at e
  by_cases h121 : i < 123
  · have e := checked area121 (by omega : i - 121 < 2)
    rwa [show 121+(i-121) = i by omega] at e
  by_cases h123 : i < 125
  · have e := checked area123 (by omega : i - 123 < 2)
    rwa [show 123+(i-123) = i by omega] at e
  by_cases h125 : i < 126
  · have e := checked area125 (by omega : i - 125 < 1)
    rwa [show 125+(i-125) = i by omega] at e
  by_cases h126 : i < 127
  · have e := checked area126 (by omega : i - 126 < 1)
    rwa [show 126+(i-126) = i by omega] at e
  omega

end JFive
