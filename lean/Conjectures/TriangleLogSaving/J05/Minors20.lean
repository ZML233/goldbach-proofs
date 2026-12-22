import Conjectures.TriangleLogSaving.J05.CheckDefs

namespace JFive

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area102 : check 1 (fun i => checkAt (102+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area103 : check 1 (fun i => checkAt (103+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area104 : check 1 (fun i => checkAt (104+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area105 : check 1 (fun i => checkAt (105+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area106 : check 1 (fun i => checkAt (106+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area107 : check 1 (fun i => checkAt (107+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area108 : check 1 (fun i => checkAt (108+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area109 : check 1 (fun i => checkAt (109+i)) = true := by decide +kernel

theorem bandOK20 (i : ℕ) (hl : 102 ≤ i) (hr : i < 110) : checkAt i = true := by
  by_cases h102 : i < 103
  · have e := checked area102 (by omega : i - 102 < 1)
    rwa [show 102+(i-102) = i by omega] at e
  by_cases h103 : i < 104
  · have e := checked area103 (by omega : i - 103 < 1)
    rwa [show 103+(i-103) = i by omega] at e
  by_cases h104 : i < 105
  · have e := checked area104 (by omega : i - 104 < 1)
    rwa [show 104+(i-104) = i by omega] at e
  by_cases h105 : i < 106
  · have e := checked area105 (by omega : i - 105 < 1)
    rwa [show 105+(i-105) = i by omega] at e
  by_cases h106 : i < 107
  · have e := checked area106 (by omega : i - 106 < 1)
    rwa [show 106+(i-106) = i by omega] at e
  by_cases h107 : i < 108
  · have e := checked area107 (by omega : i - 107 < 1)
    rwa [show 107+(i-107) = i by omega] at e
  by_cases h108 : i < 109
  · have e := checked area108 (by omega : i - 108 < 1)
    rwa [show 108+(i-108) = i by omega] at e
  by_cases h109 : i < 110
  · have e := checked area109 (by omega : i - 109 < 1)
    rwa [show 109+(i-109) = i by omega] at e
  omega

end JFive
