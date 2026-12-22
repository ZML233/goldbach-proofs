import Conjectures.TriangleLogSaving.J05.CheckDefs

namespace JFive

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area36 : check 1 (fun i => checkAt (36+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area37 : check 1 (fun i => checkAt (37+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area38 : check 1 (fun i => checkAt (38+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area39 : check 1 (fun i => checkAt (39+i)) = true := by decide +kernel

theorem bandOK8 (i : ℕ) (hl : 36 ≤ i) (hr : i < 40) : checkAt i = true := by
  by_cases h36 : i < 37
  · have e := checked area36 (by omega : i - 36 < 1)
    rwa [show 36+(i-36) = i by omega] at e
  by_cases h37 : i < 38
  · have e := checked area37 (by omega : i - 37 < 1)
    rwa [show 37+(i-37) = i by omega] at e
  by_cases h38 : i < 39
  · have e := checked area38 (by omega : i - 38 < 1)
    rwa [show 38+(i-38) = i by omega] at e
  by_cases h39 : i < 40
  · have e := checked area39 (by omega : i - 39 < 1)
    rwa [show 39+(i-39) = i by omega] at e
  omega

end JFive
