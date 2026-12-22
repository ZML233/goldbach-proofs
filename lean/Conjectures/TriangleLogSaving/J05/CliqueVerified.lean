import Conjectures.TriangleLogSaving.J05.Scan

namespace JFive

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem zone0 : check 60 (fun i => noFourB (0+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem zone60 : check 60 (fun i => noFourB (60+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem zone120 : check 59 (fun i => noFourB (120+i)) = true := by decide +kernel

theorem no_four {i : ℕ} (hi : i < 179) : noFourB i = true := by
  by_cases h0 : i < 60
  · have e := checked zone0 (by omega : i - 0 < 60)
    rwa [show 0+(i-0) = i by omega] at e
  by_cases h60 : i < 120
  · have e := checked zone60 (by omega : i - 60 < 60)
    rwa [show 60+(i-60) = i by omega] at e
  by_cases h120 : i < 179
  · have e := checked zone120 (by omega : i - 120 < 59)
    rwa [show 120+(i-120) = i by omega] at e
  omega

end JFive
