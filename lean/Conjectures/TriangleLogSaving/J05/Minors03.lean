import Conjectures.TriangleLogSaving.J05.CheckDefs

namespace JFive

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area11 : check 1 (fun i => checkAt (11+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area12 : check 1 (fun i => checkAt (12+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area13 : check 1 (fun i => checkAt (13+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area14 : check 1 (fun i => checkAt (14+i)) = true := by decide +kernel

theorem bandOK3 (i : ℕ) (hl : 11 ≤ i) (hr : i < 15) : checkAt i = true := by
  by_cases h11 : i < 12
  · have e := checked area11 (by omega : i - 11 < 1)
    rwa [show 11+(i-11) = i by omega] at e
  by_cases h12 : i < 13
  · have e := checked area12 (by omega : i - 12 < 1)
    rwa [show 12+(i-12) = i by omega] at e
  by_cases h13 : i < 14
  · have e := checked area13 (by omega : i - 13 < 1)
    rwa [show 13+(i-13) = i by omega] at e
  by_cases h14 : i < 15
  · have e := checked area14 (by omega : i - 14 < 1)
    rwa [show 14+(i-14) = i by omega] at e
  omega

end JFive
