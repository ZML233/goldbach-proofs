import Conjectures.TriangleLogSaving.J05.CheckDefs

namespace JFive

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area90 : check 1 (fun i => checkAt (90+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area91 : check 1 (fun i => checkAt (91+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area92 : check 1 (fun i => checkAt (92+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area93 : check 1 (fun i => checkAt (93+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area94 : check 1 (fun i => checkAt (94+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area95 : check 1 (fun i => checkAt (95+i)) = true := by decide +kernel

theorem bandOK18 (i : ℕ) (hl : 90 ≤ i) (hr : i < 96) : checkAt i = true := by
  by_cases h90 : i < 91
  · have e := checked area90 (by omega : i - 90 < 1)
    rwa [show 90+(i-90) = i by omega] at e
  by_cases h91 : i < 92
  · have e := checked area91 (by omega : i - 91 < 1)
    rwa [show 91+(i-91) = i by omega] at e
  by_cases h92 : i < 93
  · have e := checked area92 (by omega : i - 92 < 1)
    rwa [show 92+(i-92) = i by omega] at e
  by_cases h93 : i < 94
  · have e := checked area93 (by omega : i - 93 < 1)
    rwa [show 93+(i-93) = i by omega] at e
  by_cases h94 : i < 95
  · have e := checked area94 (by omega : i - 94 < 1)
    rwa [show 94+(i-94) = i by omega] at e
  by_cases h95 : i < 96
  · have e := checked area95 (by omega : i - 95 < 1)
    rwa [show 95+(i-95) = i by omega] at e
  omega

end JFive
