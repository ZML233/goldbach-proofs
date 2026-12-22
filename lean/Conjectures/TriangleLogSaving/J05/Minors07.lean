import Conjectures.TriangleLogSaving.J05.CheckDefs

namespace JFive

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area30 : check 1 (fun i => checkAt (30+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area31 : check 1 (fun i => checkAt (31+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area32 : check 1 (fun i => checkAt (32+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area33 : check 1 (fun i => checkAt (33+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area34 : check 1 (fun i => checkAt (34+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area35 : check 1 (fun i => checkAt (35+i)) = true := by decide +kernel

theorem bandOK7 (i : ℕ) (hl : 30 ≤ i) (hr : i < 36) : checkAt i = true := by
  by_cases h30 : i < 31
  · have e := checked area30 (by omega : i - 30 < 1)
    rwa [show 30+(i-30) = i by omega] at e
  by_cases h31 : i < 32
  · have e := checked area31 (by omega : i - 31 < 1)
    rwa [show 31+(i-31) = i by omega] at e
  by_cases h32 : i < 33
  · have e := checked area32 (by omega : i - 32 < 1)
    rwa [show 32+(i-32) = i by omega] at e
  by_cases h33 : i < 34
  · have e := checked area33 (by omega : i - 33 < 1)
    rwa [show 33+(i-33) = i by omega] at e
  by_cases h34 : i < 35
  · have e := checked area34 (by omega : i - 34 < 1)
    rwa [show 34+(i-34) = i by omega] at e
  by_cases h35 : i < 36
  · have e := checked area35 (by omega : i - 35 < 1)
    rwa [show 35+(i-35) = i by omega] at e
  omega

end JFive
