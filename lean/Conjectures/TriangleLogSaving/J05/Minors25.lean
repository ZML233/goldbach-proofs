import Conjectures.TriangleLogSaving.J05.CheckDefs

namespace JFive

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area145 : check 2 (fun i => checkAt (145+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area147 : check 2 (fun i => checkAt (147+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area149 : check 2 (fun i => checkAt (149+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area151 : check 2 (fun i => checkAt (151+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area153 : check 2 (fun i => checkAt (153+i)) = true := by decide +kernel

theorem bandOK25 (i : ℕ) (hl : 145 ≤ i) (hr : i < 155) : checkAt i = true := by
  by_cases h145 : i < 147
  · have e := checked area145 (by omega : i - 145 < 2)
    rwa [show 145+(i-145) = i by omega] at e
  by_cases h147 : i < 149
  · have e := checked area147 (by omega : i - 147 < 2)
    rwa [show 147+(i-147) = i by omega] at e
  by_cases h149 : i < 151
  · have e := checked area149 (by omega : i - 149 < 2)
    rwa [show 149+(i-149) = i by omega] at e
  by_cases h151 : i < 153
  · have e := checked area151 (by omega : i - 151 < 2)
    rwa [show 151+(i-151) = i by omega] at e
  by_cases h153 : i < 155
  · have e := checked area153 (by omega : i - 153 < 2)
    rwa [show 153+(i-153) = i by omega] at e
  omega

end JFive
