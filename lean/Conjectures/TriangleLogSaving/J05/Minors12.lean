import Conjectures.TriangleLogSaving.J05.CheckDefs

namespace JFive

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area56 : check 1 (fun i => checkAt (56+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area57 : check 1 (fun i => checkAt (57+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area58 : check 1 (fun i => checkAt (58+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area59 : check 1 (fun i => checkAt (59+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area60 : check 1 (fun i => checkAt (60+i)) = true := by decide +kernel

theorem bandOK12 (i : ℕ) (hl : 56 ≤ i) (hr : i < 61) : checkAt i = true := by
  by_cases h56 : i < 57
  · have e := checked area56 (by omega : i - 56 < 1)
    rwa [show 56+(i-56) = i by omega] at e
  by_cases h57 : i < 58
  · have e := checked area57 (by omega : i - 57 < 1)
    rwa [show 57+(i-57) = i by omega] at e
  by_cases h58 : i < 59
  · have e := checked area58 (by omega : i - 58 < 1)
    rwa [show 58+(i-58) = i by omega] at e
  by_cases h59 : i < 60
  · have e := checked area59 (by omega : i - 59 < 1)
    rwa [show 59+(i-59) = i by omega] at e
  by_cases h60 : i < 61
  · have e := checked area60 (by omega : i - 60 < 1)
    rwa [show 60+(i-60) = i by omega] at e
  omega

end JFive
