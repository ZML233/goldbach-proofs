import Conjectures.TriangleLogSaving.J05.CheckDefs

namespace JFive

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area51 : check 1 (fun i => checkAt (51+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area52 : check 1 (fun i => checkAt (52+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area53 : check 1 (fun i => checkAt (53+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area54 : check 1 (fun i => checkAt (54+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area55 : check 1 (fun i => checkAt (55+i)) = true := by decide +kernel

theorem bandOK11 (i : ℕ) (hl : 51 ≤ i) (hr : i < 56) : checkAt i = true := by
  by_cases h51 : i < 52
  · have e := checked area51 (by omega : i - 51 < 1)
    rwa [show 51+(i-51) = i by omega] at e
  by_cases h52 : i < 53
  · have e := checked area52 (by omega : i - 52 < 1)
    rwa [show 52+(i-52) = i by omega] at e
  by_cases h53 : i < 54
  · have e := checked area53 (by omega : i - 53 < 1)
    rwa [show 53+(i-53) = i by omega] at e
  by_cases h54 : i < 55
  · have e := checked area54 (by omega : i - 54 < 1)
    rwa [show 54+(i-54) = i by omega] at e
  by_cases h55 : i < 56
  · have e := checked area55 (by omega : i - 55 < 1)
    rwa [show 55+(i-55) = i by omega] at e
  omega

end JFive
