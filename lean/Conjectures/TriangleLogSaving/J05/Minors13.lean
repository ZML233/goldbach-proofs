import Conjectures.TriangleLogSaving.J05.CheckDefs

namespace JFive

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area61 : check 1 (fun i => checkAt (61+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area62 : check 1 (fun i => checkAt (62+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area63 : check 1 (fun i => checkAt (63+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area64 : check 1 (fun i => checkAt (64+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area65 : check 1 (fun i => checkAt (65+i)) = true := by decide +kernel

theorem bandOK13 (i : ℕ) (hl : 61 ≤ i) (hr : i < 66) : checkAt i = true := by
  by_cases h61 : i < 62
  · have e := checked area61 (by omega : i - 61 < 1)
    rwa [show 61+(i-61) = i by omega] at e
  by_cases h62 : i < 63
  · have e := checked area62 (by omega : i - 62 < 1)
    rwa [show 62+(i-62) = i by omega] at e
  by_cases h63 : i < 64
  · have e := checked area63 (by omega : i - 63 < 1)
    rwa [show 63+(i-63) = i by omega] at e
  by_cases h64 : i < 65
  · have e := checked area64 (by omega : i - 64 < 1)
    rwa [show 64+(i-64) = i by omega] at e
  by_cases h65 : i < 66
  · have e := checked area65 (by omega : i - 65 < 1)
    rwa [show 65+(i-65) = i by omega] at e
  omega

end JFive
