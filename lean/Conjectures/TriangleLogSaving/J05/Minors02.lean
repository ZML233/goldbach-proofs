import Conjectures.TriangleLogSaving.J05.CheckDefs

namespace JFive

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area7 : check 1 (fun i => checkAt (7+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area8 : check 1 (fun i => checkAt (8+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area9 : check 1 (fun i => checkAt (9+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area10 : check 1 (fun i => checkAt (10+i)) = true := by decide +kernel

theorem bandOK2 (i : ℕ) (hl : 7 ≤ i) (hr : i < 11) : checkAt i = true := by
  by_cases h7 : i < 8
  · have e := checked area7 (by omega : i - 7 < 1)
    rwa [show 7+(i-7) = i by omega] at e
  by_cases h8 : i < 9
  · have e := checked area8 (by omega : i - 8 < 1)
    rwa [show 8+(i-8) = i by omega] at e
  by_cases h9 : i < 10
  · have e := checked area9 (by omega : i - 9 < 1)
    rwa [show 9+(i-9) = i by omega] at e
  by_cases h10 : i < 11
  · have e := checked area10 (by omega : i - 10 < 1)
    rwa [show 10+(i-10) = i by omega] at e
  omega

end JFive
