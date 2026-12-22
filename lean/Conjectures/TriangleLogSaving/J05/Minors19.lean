import Conjectures.TriangleLogSaving.J05.CheckDefs

namespace JFive

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area96 : check 1 (fun i => checkAt (96+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area97 : check 1 (fun i => checkAt (97+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area98 : check 1 (fun i => checkAt (98+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area99 : check 1 (fun i => checkAt (99+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area100 : check 1 (fun i => checkAt (100+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area101 : check 1 (fun i => checkAt (101+i)) = true := by decide +kernel

theorem bandOK19 (i : ℕ) (hl : 96 ≤ i) (hr : i < 102) : checkAt i = true := by
  by_cases h96 : i < 97
  · have e := checked area96 (by omega : i - 96 < 1)
    rwa [show 96+(i-96) = i by omega] at e
  by_cases h97 : i < 98
  · have e := checked area97 (by omega : i - 97 < 1)
    rwa [show 97+(i-97) = i by omega] at e
  by_cases h98 : i < 99
  · have e := checked area98 (by omega : i - 98 < 1)
    rwa [show 98+(i-98) = i by omega] at e
  by_cases h99 : i < 100
  · have e := checked area99 (by omega : i - 99 < 1)
    rwa [show 99+(i-99) = i by omega] at e
  by_cases h100 : i < 101
  · have e := checked area100 (by omega : i - 100 < 1)
    rwa [show 100+(i-100) = i by omega] at e
  by_cases h101 : i < 102
  · have e := checked area101 (by omega : i - 101 < 1)
    rwa [show 101+(i-101) = i by omega] at e
  omega

end JFive
