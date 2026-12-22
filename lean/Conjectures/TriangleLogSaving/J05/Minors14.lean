import Conjectures.TriangleLogSaving.J05.CheckDefs

namespace JFive

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area66 : check 1 (fun i => checkAt (66+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area67 : check 1 (fun i => checkAt (67+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area68 : check 1 (fun i => checkAt (68+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area69 : check 1 (fun i => checkAt (69+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area70 : check 1 (fun i => checkAt (70+i)) = true := by decide +kernel

theorem bandOK14 (i : ℕ) (hl : 66 ≤ i) (hr : i < 71) : checkAt i = true := by
  by_cases h66 : i < 67
  · have e := checked area66 (by omega : i - 66 < 1)
    rwa [show 66+(i-66) = i by omega] at e
  by_cases h67 : i < 68
  · have e := checked area67 (by omega : i - 67 < 1)
    rwa [show 67+(i-67) = i by omega] at e
  by_cases h68 : i < 69
  · have e := checked area68 (by omega : i - 68 < 1)
    rwa [show 68+(i-68) = i by omega] at e
  by_cases h69 : i < 70
  · have e := checked area69 (by omega : i - 69 < 1)
    rwa [show 69+(i-69) = i by omega] at e
  by_cases h70 : i < 71
  · have e := checked area70 (by omega : i - 70 < 1)
    rwa [show 70+(i-70) = i by omega] at e
  omega

end JFive
