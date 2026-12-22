import Conjectures.TriangleLogSaving.J05.CheckDefs

namespace JFive

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area0 : check 1 (fun i => checkAt (0+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area1 : check 1 (fun i => checkAt (1+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area2 : check 1 (fun i => checkAt (2+i)) = true := by decide +kernel

theorem bandOK0 (i : ℕ) (hl : 0 ≤ i) (hr : i < 3) : checkAt i = true := by
  by_cases h0 : i < 1
  · have e := checked area0 (by omega : i - 0 < 1)
    rwa [show 0+(i-0) = i by omega] at e
  by_cases h1 : i < 2
  · have e := checked area1 (by omega : i - 1 < 1)
    rwa [show 1+(i-1) = i by omega] at e
  by_cases h2 : i < 3
  · have e := checked area2 (by omega : i - 2 < 1)
    rwa [show 2+(i-2) = i by omega] at e
  omega

end JFive
