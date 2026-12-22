import Conjectures.TriangleLogSaving.J05.CheckDefs

namespace JFive

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area127 : check 2 (fun i => checkAt (127+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area129 : check 2 (fun i => checkAt (129+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area131 : check 1 (fun i => checkAt (131+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area132 : check 2 (fun i => checkAt (132+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area134 : check 2 (fun i => checkAt (134+i)) = true := by decide +kernel

theorem bandOK23 (i : ℕ) (hl : 127 ≤ i) (hr : i < 136) : checkAt i = true := by
  by_cases h127 : i < 129
  · have e := checked area127 (by omega : i - 127 < 2)
    rwa [show 127+(i-127) = i by omega] at e
  by_cases h129 : i < 131
  · have e := checked area129 (by omega : i - 129 < 2)
    rwa [show 129+(i-129) = i by omega] at e
  by_cases h131 : i < 132
  · have e := checked area131 (by omega : i - 131 < 1)
    rwa [show 131+(i-131) = i by omega] at e
  by_cases h132 : i < 134
  · have e := checked area132 (by omega : i - 132 < 2)
    rwa [show 132+(i-132) = i by omega] at e
  by_cases h134 : i < 136
  · have e := checked area134 (by omega : i - 134 < 2)
    rwa [show 134+(i-134) = i by omega] at e
  omega

end JFive
