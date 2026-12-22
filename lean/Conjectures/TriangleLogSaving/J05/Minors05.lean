import Conjectures.TriangleLogSaving.J05.CheckDefs

namespace JFive

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area19 : check 1 (fun i => checkAt (19+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area20 : check 1 (fun i => checkAt (20+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area21 : check 1 (fun i => checkAt (21+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area22 : check 1 (fun i => checkAt (22+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area23 : check 1 (fun i => checkAt (23+i)) = true := by decide +kernel

theorem bandOK5 (i : ℕ) (hl : 19 ≤ i) (hr : i < 24) : checkAt i = true := by
  by_cases h19 : i < 20
  · have e := checked area19 (by omega : i - 19 < 1)
    rwa [show 19+(i-19) = i by omega] at e
  by_cases h20 : i < 21
  · have e := checked area20 (by omega : i - 20 < 1)
    rwa [show 20+(i-20) = i by omega] at e
  by_cases h21 : i < 22
  · have e := checked area21 (by omega : i - 21 < 1)
    rwa [show 21+(i-21) = i by omega] at e
  by_cases h22 : i < 23
  · have e := checked area22 (by omega : i - 22 < 1)
    rwa [show 22+(i-22) = i by omega] at e
  by_cases h23 : i < 24
  · have e := checked area23 (by omega : i - 23 < 1)
    rwa [show 23+(i-23) = i by omega] at e
  omega

end JFive
