import Conjectures.TriangleLogSaving.J05.CheckDefs

namespace JFive

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area77 : check 1 (fun i => checkAt (77+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area78 : check 1 (fun i => checkAt (78+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area79 : check 1 (fun i => checkAt (79+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area80 : check 1 (fun i => checkAt (80+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area81 : check 1 (fun i => checkAt (81+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area82 : check 1 (fun i => checkAt (82+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area83 : check 1 (fun i => checkAt (83+i)) = true := by decide +kernel

theorem bandOK16 (i : ℕ) (hl : 77 ≤ i) (hr : i < 84) : checkAt i = true := by
  by_cases h77 : i < 78
  · have e := checked area77 (by omega : i - 77 < 1)
    rwa [show 77+(i-77) = i by omega] at e
  by_cases h78 : i < 79
  · have e := checked area78 (by omega : i - 78 < 1)
    rwa [show 78+(i-78) = i by omega] at e
  by_cases h79 : i < 80
  · have e := checked area79 (by omega : i - 79 < 1)
    rwa [show 79+(i-79) = i by omega] at e
  by_cases h80 : i < 81
  · have e := checked area80 (by omega : i - 80 < 1)
    rwa [show 80+(i-80) = i by omega] at e
  by_cases h81 : i < 82
  · have e := checked area81 (by omega : i - 81 < 1)
    rwa [show 81+(i-81) = i by omega] at e
  by_cases h82 : i < 83
  · have e := checked area82 (by omega : i - 82 < 1)
    rwa [show 82+(i-82) = i by omega] at e
  by_cases h83 : i < 84
  · have e := checked area83 (by omega : i - 83 < 1)
    rwa [show 83+(i-83) = i by omega] at e
  omega

end JFive
