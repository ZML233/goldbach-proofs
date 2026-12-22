import Conjectures.TriangleLogSaving.J05.CheckDefs

namespace JFive

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area84 : check 1 (fun i => checkAt (84+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area85 : check 1 (fun i => checkAt (85+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area86 : check 1 (fun i => checkAt (86+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area87 : check 1 (fun i => checkAt (87+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area88 : check 1 (fun i => checkAt (88+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area89 : check 1 (fun i => checkAt (89+i)) = true := by decide +kernel

theorem bandOK17 (i : ℕ) (hl : 84 ≤ i) (hr : i < 90) : checkAt i = true := by
  by_cases h84 : i < 85
  · have e := checked area84 (by omega : i - 84 < 1)
    rwa [show 84+(i-84) = i by omega] at e
  by_cases h85 : i < 86
  · have e := checked area85 (by omega : i - 85 < 1)
    rwa [show 85+(i-85) = i by omega] at e
  by_cases h86 : i < 87
  · have e := checked area86 (by omega : i - 86 < 1)
    rwa [show 86+(i-86) = i by omega] at e
  by_cases h87 : i < 88
  · have e := checked area87 (by omega : i - 87 < 1)
    rwa [show 87+(i-87) = i by omega] at e
  by_cases h88 : i < 89
  · have e := checked area88 (by omega : i - 88 < 1)
    rwa [show 88+(i-88) = i by omega] at e
  by_cases h89 : i < 90
  · have e := checked area89 (by omega : i - 89 < 1)
    rwa [show 89+(i-89) = i by omega] at e
  omega

end JFive
