import Conjectures.TriangleLogSaving.J05.CheckDefs

namespace JFive

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area167 : check 2 (fun i => checkAt (167+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area169 : check 2 (fun i => checkAt (169+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area171 : check 2 (fun i => checkAt (171+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area173 : check 1 (fun i => checkAt (173+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area174 : check 1 (fun i => checkAt (174+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area175 : check 2 (fun i => checkAt (175+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area177 : check 9 (fun i => checkAt (177+i)) = true := by decide +kernel

theorem bandOK27 (i : ℕ) (hl : 167 ≤ i) (hr : i < 186) : checkAt i = true := by
  by_cases h167 : i < 169
  · have e := checked area167 (by omega : i - 167 < 2)
    rwa [show 167+(i-167) = i by omega] at e
  by_cases h169 : i < 171
  · have e := checked area169 (by omega : i - 169 < 2)
    rwa [show 169+(i-169) = i by omega] at e
  by_cases h171 : i < 173
  · have e := checked area171 (by omega : i - 171 < 2)
    rwa [show 171+(i-171) = i by omega] at e
  by_cases h173 : i < 174
  · have e := checked area173 (by omega : i - 173 < 1)
    rwa [show 173+(i-173) = i by omega] at e
  by_cases h174 : i < 175
  · have e := checked area174 (by omega : i - 174 < 1)
    rwa [show 174+(i-174) = i by omega] at e
  by_cases h175 : i < 177
  · have e := checked area175 (by omega : i - 175 < 2)
    rwa [show 175+(i-175) = i by omega] at e
  by_cases h177 : i < 186
  · have e := checked area177 (by omega : i - 177 < 9)
    rwa [show 177+(i-177) = i by omega] at e
  omega

end JFive
