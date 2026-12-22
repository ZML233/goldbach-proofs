import Conjectures.TriangleLogSaving.J05.CheckDefs

namespace JFive

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area286 : check 20 (fun i => checkAt (286+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area306 : check 20 (fun i => checkAt (306+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area326 : check 20 (fun i => checkAt (326+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area346 : check 20 (fun i => checkAt (346+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area366 : check 20 (fun i => checkAt (366+i)) = true := by decide +kernel

theorem bandOK29 (i : ℕ) (hl : 286 ≤ i) (hr : i < 386) : checkAt i = true := by
  by_cases h286 : i < 306
  · have e := checked area286 (by omega : i - 286 < 20)
    rwa [show 286+(i-286) = i by omega] at e
  by_cases h306 : i < 326
  · have e := checked area306 (by omega : i - 306 < 20)
    rwa [show 306+(i-306) = i by omega] at e
  by_cases h326 : i < 346
  · have e := checked area326 (by omega : i - 326 < 20)
    rwa [show 326+(i-326) = i by omega] at e
  by_cases h346 : i < 366
  · have e := checked area346 (by omega : i - 346 < 20)
    rwa [show 346+(i-346) = i by omega] at e
  by_cases h366 : i < 386
  · have e := checked area366 (by omega : i - 366 < 20)
    rwa [show 366+(i-366) = i by omega] at e
  omega

end JFive
