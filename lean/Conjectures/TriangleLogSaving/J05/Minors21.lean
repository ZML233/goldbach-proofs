import Conjectures.TriangleLogSaving.J05.CheckDefs

namespace JFive

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area110 : check 1 (fun i => checkAt (110+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area111 : check 1 (fun i => checkAt (111+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area112 : check 1 (fun i => checkAt (112+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area113 : check 1 (fun i => checkAt (113+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area114 : check 1 (fun i => checkAt (114+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area115 : check 1 (fun i => checkAt (115+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area116 : check 1 (fun i => checkAt (116+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area117 : check 1 (fun i => checkAt (117+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area118 : check 1 (fun i => checkAt (118+i)) = true := by decide +kernel

theorem bandOK21 (i : ℕ) (hl : 110 ≤ i) (hr : i < 119) : checkAt i = true := by
  by_cases h110 : i < 111
  · have e := checked area110 (by omega : i - 110 < 1)
    rwa [show 110+(i-110) = i by omega] at e
  by_cases h111 : i < 112
  · have e := checked area111 (by omega : i - 111 < 1)
    rwa [show 111+(i-111) = i by omega] at e
  by_cases h112 : i < 113
  · have e := checked area112 (by omega : i - 112 < 1)
    rwa [show 112+(i-112) = i by omega] at e
  by_cases h113 : i < 114
  · have e := checked area113 (by omega : i - 113 < 1)
    rwa [show 113+(i-113) = i by omega] at e
  by_cases h114 : i < 115
  · have e := checked area114 (by omega : i - 114 < 1)
    rwa [show 114+(i-114) = i by omega] at e
  by_cases h115 : i < 116
  · have e := checked area115 (by omega : i - 115 < 1)
    rwa [show 115+(i-115) = i by omega] at e
  by_cases h116 : i < 117
  · have e := checked area116 (by omega : i - 116 < 1)
    rwa [show 116+(i-116) = i by omega] at e
  by_cases h117 : i < 118
  · have e := checked area117 (by omega : i - 117 < 1)
    rwa [show 117+(i-117) = i by omega] at e
  by_cases h118 : i < 119
  · have e := checked area118 (by omega : i - 118 < 1)
    rwa [show 118+(i-118) = i by omega] at e
  omega

end JFive
