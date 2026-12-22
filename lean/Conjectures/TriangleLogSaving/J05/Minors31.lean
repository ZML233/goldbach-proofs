import Conjectures.TriangleLogSaving.J05.CheckDefs

namespace JFive

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area486 : check 20 (fun i => checkAt (486+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area506 : check 20 (fun i => checkAt (506+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area526 : check 14 (fun i => checkAt (526+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area540 : check 7 (fun i => checkAt (540+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area547 : check 7 (fun i => checkAt (547+i)) = true := by decide +kernel

theorem bandOK31 (i : ℕ) (hl : 486 ≤ i) (hr : i < 554) : checkAt i = true := by
  by_cases h486 : i < 506
  · have e := checked area486 (by omega : i - 486 < 20)
    rwa [show 486+(i-486) = i by omega] at e
  by_cases h506 : i < 526
  · have e := checked area506 (by omega : i - 506 < 20)
    rwa [show 506+(i-506) = i by omega] at e
  by_cases h526 : i < 540
  · have e := checked area526 (by omega : i - 526 < 14)
    rwa [show 526+(i-526) = i by omega] at e
  by_cases h540 : i < 547
  · have e := checked area540 (by omega : i - 540 < 7)
    rwa [show 540+(i-540) = i by omega] at e
  by_cases h547 : i < 554
  · have e := checked area547 (by omega : i - 547 < 7)
    rwa [show 547+(i-547) = i by omega] at e
  omega

end JFive
