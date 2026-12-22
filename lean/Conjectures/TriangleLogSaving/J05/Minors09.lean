import Conjectures.TriangleLogSaving.J05.CheckDefs

namespace JFive

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area40 : check 1 (fun i => checkAt (40+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area41 : check 1 (fun i => checkAt (41+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area42 : check 1 (fun i => checkAt (42+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area43 : check 1 (fun i => checkAt (43+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area44 : check 1 (fun i => checkAt (44+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area45 : check 1 (fun i => checkAt (45+i)) = true := by decide +kernel

theorem bandOK9 (i : ℕ) (hl : 40 ≤ i) (hr : i < 46) : checkAt i = true := by
  by_cases h40 : i < 41
  · have e := checked area40 (by omega : i - 40 < 1)
    rwa [show 40+(i-40) = i by omega] at e
  by_cases h41 : i < 42
  · have e := checked area41 (by omega : i - 41 < 1)
    rwa [show 41+(i-41) = i by omega] at e
  by_cases h42 : i < 43
  · have e := checked area42 (by omega : i - 42 < 1)
    rwa [show 42+(i-42) = i by omega] at e
  by_cases h43 : i < 44
  · have e := checked area43 (by omega : i - 43 < 1)
    rwa [show 43+(i-43) = i by omega] at e
  by_cases h44 : i < 45
  · have e := checked area44 (by omega : i - 44 < 1)
    rwa [show 44+(i-44) = i by omega] at e
  by_cases h45 : i < 46
  · have e := checked area45 (by omega : i - 45 < 1)
    rwa [show 45+(i-45) = i by omega] at e
  omega

end JFive
