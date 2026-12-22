import Conjectures.TriangleLogSaving.J05.CheckDefs

namespace JFive

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area15 : check 1 (fun i => checkAt (15+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area16 : check 1 (fun i => checkAt (16+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area17 : check 1 (fun i => checkAt (17+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area18 : check 1 (fun i => checkAt (18+i)) = true := by decide +kernel

theorem bandOK4 (i : ℕ) (hl : 15 ≤ i) (hr : i < 19) : checkAt i = true := by
  by_cases h15 : i < 16
  · have e := checked area15 (by omega : i - 15 < 1)
    rwa [show 15+(i-15) = i by omega] at e
  by_cases h16 : i < 17
  · have e := checked area16 (by omega : i - 16 < 1)
    rwa [show 16+(i-16) = i by omega] at e
  by_cases h17 : i < 18
  · have e := checked area17 (by omega : i - 17 < 1)
    rwa [show 17+(i-17) = i by omega] at e
  by_cases h18 : i < 19
  · have e := checked area18 (by omega : i - 18 < 1)
    rwa [show 18+(i-18) = i by omega] at e
  omega

end JFive
