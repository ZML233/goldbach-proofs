import Conjectures.TriangleLogSaving.J05.Weights

namespace JFive

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem zone0 : check 76 (fun i => coordB (0+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem zone76 : check 76 (fun i => coordB (76+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem zone152 : check 76 (fun i => coordB (152+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem zone228 : check 76 (fun i => coordB (228+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem zone304 : check 76 (fun i => coordB (304+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem zone380 : check 76 (fun i => coordB (380+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem zone456 : check 76 (fun i => coordB (456+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem zone532 : check 76 (fun i => coordB (532+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem zone608 : check 76 (fun i => coordB (608+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem zone684 : check 76 (fun i => coordB (684+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem zone760 : check 76 (fun i => coordB (760+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem zone836 : check 76 (fun i => coordB (836+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem zone912 : check 4 (fun i => coordB (912+i)) = true := by decide +kernel

theorem coord_checked {i : ℕ} (hi : i < 916) : coordB i = true := by
  by_cases h0 : i < 76
  · have e := checked zone0 (by omega : i - 0 < 76)
    rwa [show 0+(i-0) = i by omega] at e
  by_cases h76 : i < 152
  · have e := checked zone76 (by omega : i - 76 < 76)
    rwa [show 76+(i-76) = i by omega] at e
  by_cases h152 : i < 228
  · have e := checked zone152 (by omega : i - 152 < 76)
    rwa [show 152+(i-152) = i by omega] at e
  by_cases h228 : i < 304
  · have e := checked zone228 (by omega : i - 228 < 76)
    rwa [show 228+(i-228) = i by omega] at e
  by_cases h304 : i < 380
  · have e := checked zone304 (by omega : i - 304 < 76)
    rwa [show 304+(i-304) = i by omega] at e
  by_cases h380 : i < 456
  · have e := checked zone380 (by omega : i - 380 < 76)
    rwa [show 380+(i-380) = i by omega] at e
  by_cases h456 : i < 532
  · have e := checked zone456 (by omega : i - 456 < 76)
    rwa [show 456+(i-456) = i by omega] at e
  by_cases h532 : i < 608
  · have e := checked zone532 (by omega : i - 532 < 76)
    rwa [show 532+(i-532) = i by omega] at e
  by_cases h608 : i < 684
  · have e := checked zone608 (by omega : i - 608 < 76)
    rwa [show 608+(i-608) = i by omega] at e
  by_cases h684 : i < 760
  · have e := checked zone684 (by omega : i - 684 < 76)
    rwa [show 684+(i-684) = i by omega] at e
  by_cases h760 : i < 836
  · have e := checked zone760 (by omega : i - 760 < 76)
    rwa [show 760+(i-760) = i by omega] at e
  by_cases h836 : i < 912
  · have e := checked zone836 (by omega : i - 836 < 76)
    rwa [show 836+(i-836) = i by omega] at e
  by_cases h912 : i < 916
  · have e := checked zone912 (by omega : i - 912 < 4)
    rwa [show 912+(i-912) = i by omega] at e
  omega

end JFive
