import Conjectures.TriangleLogSaving.J05.CheckDefs

namespace JFive

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area136 : check 2 (fun i => checkAt (136+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area138 : check 2 (fun i => checkAt (138+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area140 : check 2 (fun i => checkAt (140+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area142 : check 2 (fun i => checkAt (142+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area144 : check 1 (fun i => checkAt (144+i)) = true := by decide +kernel

theorem bandOK24 (i : ℕ) (hl : 136 ≤ i) (hr : i < 145) : checkAt i = true := by
  by_cases h136 : i < 138
  · have e := checked area136 (by omega : i - 136 < 2)
    rwa [show 136+(i-136) = i by omega] at e
  by_cases h138 : i < 140
  · have e := checked area138 (by omega : i - 138 < 2)
    rwa [show 138+(i-138) = i by omega] at e
  by_cases h140 : i < 142
  · have e := checked area140 (by omega : i - 140 < 2)
    rwa [show 140+(i-140) = i by omega] at e
  by_cases h142 : i < 144
  · have e := checked area142 (by omega : i - 142 < 2)
    rwa [show 142+(i-142) = i by omega] at e
  by_cases h144 : i < 145
  · have e := checked area144 (by omega : i - 144 < 1)
    rwa [show 144+(i-144) = i by omega] at e
  omega

end JFive
