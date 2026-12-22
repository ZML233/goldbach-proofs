import Conjectures.TriangleLogSaving.J05.CheckDefs

namespace JFive

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area634 : check 11 (fun i => checkAt (634+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area645 : check 16 (fun i => checkAt (645+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area661 : check 20 (fun i => checkAt (661+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area681 : check 9 (fun i => checkAt (681+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area690 : check 20 (fun i => checkAt (690+i)) = true := by decide +kernel

theorem bandOK34 (i : ℕ) (hl : 634 ≤ i) (hr : i < 710) : checkAt i = true := by
  by_cases h634 : i < 645
  · have e := checked area634 (by omega : i - 634 < 11)
    rwa [show 634+(i-634) = i by omega] at e
  by_cases h645 : i < 661
  · have e := checked area645 (by omega : i - 645 < 16)
    rwa [show 645+(i-645) = i by omega] at e
  by_cases h661 : i < 681
  · have e := checked area661 (by omega : i - 661 < 20)
    rwa [show 661+(i-661) = i by omega] at e
  by_cases h681 : i < 690
  · have e := checked area681 (by omega : i - 681 < 9)
    rwa [show 681+(i-681) = i by omega] at e
  by_cases h690 : i < 710
  · have e := checked area690 (by omega : i - 690 < 20)
    rwa [show 690+(i-690) = i by omega] at e
  omega

end JFive
