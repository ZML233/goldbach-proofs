import Conjectures.TriangleLogSaving.J05.CheckDefs

namespace JFive

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area589 : check 7 (fun i => checkAt (589+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area596 : check 7 (fun i => checkAt (596+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area603 : check 11 (fun i => checkAt (603+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area614 : check 10 (fun i => checkAt (614+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area624 : check 10 (fun i => checkAt (624+i)) = true := by decide +kernel

theorem bandOK33 (i : ℕ) (hl : 589 ≤ i) (hr : i < 634) : checkAt i = true := by
  by_cases h589 : i < 596
  · have e := checked area589 (by omega : i - 589 < 7)
    rwa [show 589+(i-589) = i by omega] at e
  by_cases h596 : i < 603
  · have e := checked area596 (by omega : i - 596 < 7)
    rwa [show 596+(i-596) = i by omega] at e
  by_cases h603 : i < 614
  · have e := checked area603 (by omega : i - 603 < 11)
    rwa [show 603+(i-603) = i by omega] at e
  by_cases h614 : i < 624
  · have e := checked area614 (by omega : i - 614 < 10)
    rwa [show 614+(i-614) = i by omega] at e
  by_cases h624 : i < 634
  · have e := checked area624 (by omega : i - 624 < 10)
    rwa [show 624+(i-624) = i by omega] at e
  omega

end JFive
