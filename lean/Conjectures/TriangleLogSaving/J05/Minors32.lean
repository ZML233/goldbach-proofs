import Conjectures.TriangleLogSaving.J05.CheckDefs

namespace JFive

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area554 : check 7 (fun i => checkAt (554+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area561 : check 7 (fun i => checkAt (561+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area568 : check 7 (fun i => checkAt (568+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area575 : check 7 (fun i => checkAt (575+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area582 : check 7 (fun i => checkAt (582+i)) = true := by decide +kernel

theorem bandOK32 (i : ℕ) (hl : 554 ≤ i) (hr : i < 589) : checkAt i = true := by
  by_cases h554 : i < 561
  · have e := checked area554 (by omega : i - 554 < 7)
    rwa [show 554+(i-554) = i by omega] at e
  by_cases h561 : i < 568
  · have e := checked area561 (by omega : i - 561 < 7)
    rwa [show 561+(i-561) = i by omega] at e
  by_cases h568 : i < 575
  · have e := checked area568 (by omega : i - 568 < 7)
    rwa [show 568+(i-568) = i by omega] at e
  by_cases h575 : i < 582
  · have e := checked area575 (by omega : i - 575 < 7)
    rwa [show 575+(i-575) = i by omega] at e
  by_cases h582 : i < 589
  · have e := checked area582 (by omega : i - 582 < 7)
    rwa [show 582+(i-582) = i by omega] at e
  omega

end JFive
