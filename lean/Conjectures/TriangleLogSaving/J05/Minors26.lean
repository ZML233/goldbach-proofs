import Conjectures.TriangleLogSaving.J05.CheckDefs

namespace JFive

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area155 : check 2 (fun i => checkAt (155+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area157 : check 2 (fun i => checkAt (157+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area159 : check 2 (fun i => checkAt (159+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area161 : check 2 (fun i => checkAt (161+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area163 : check 2 (fun i => checkAt (163+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area165 : check 2 (fun i => checkAt (165+i)) = true := by decide +kernel

theorem bandOK26 (i : ℕ) (hl : 155 ≤ i) (hr : i < 167) : checkAt i = true := by
  by_cases h155 : i < 157
  · have e := checked area155 (by omega : i - 155 < 2)
    rwa [show 155+(i-155) = i by omega] at e
  by_cases h157 : i < 159
  · have e := checked area157 (by omega : i - 157 < 2)
    rwa [show 157+(i-157) = i by omega] at e
  by_cases h159 : i < 161
  · have e := checked area159 (by omega : i - 159 < 2)
    rwa [show 159+(i-159) = i by omega] at e
  by_cases h161 : i < 163
  · have e := checked area161 (by omega : i - 161 < 2)
    rwa [show 161+(i-161) = i by omega] at e
  by_cases h163 : i < 165
  · have e := checked area163 (by omega : i - 163 < 2)
    rwa [show 163+(i-163) = i by omega] at e
  by_cases h165 : i < 167
  · have e := checked area165 (by omega : i - 165 < 2)
    rwa [show 165+(i-165) = i by omega] at e
  omega

end JFive
