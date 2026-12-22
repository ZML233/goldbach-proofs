import Conjectures.TriangleLogSaving.J05.PrivateTest

namespace JFive

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem zone0 : check 96 (fun i => privateB (0+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem zone96 : check 96 (fun i => privateB (96+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem zone192 : check 96 (fun i => privateB (192+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem zone288 : check 96 (fun i => privateB (288+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem zone384 : check 96 (fun i => privateB (384+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem zone480 : check 96 (fun i => privateB (480+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem zone576 : check 96 (fun i => privateB (576+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem zone672 : check 96 (fun i => privateB (672+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem zone768 : check 96 (fun i => privateB (768+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem zone864 : check 67 (fun i => privateB (864+i)) = true := by decide +kernel

theorem verified_private {i : ℕ} (hi : i < 931) : privateB i = true := by
  by_cases h0 : i < 96
  · have e := checked zone0 (by omega : i - 0 < 96)
    rwa [show 0+(i-0) = i by omega] at e
  by_cases h96 : i < 192
  · have e := checked zone96 (by omega : i - 96 < 96)
    rwa [show 96+(i-96) = i by omega] at e
  by_cases h192 : i < 288
  · have e := checked zone192 (by omega : i - 192 < 96)
    rwa [show 192+(i-192) = i by omega] at e
  by_cases h288 : i < 384
  · have e := checked zone288 (by omega : i - 288 < 96)
    rwa [show 288+(i-288) = i by omega] at e
  by_cases h384 : i < 480
  · have e := checked zone384 (by omega : i - 384 < 96)
    rwa [show 384+(i-384) = i by omega] at e
  by_cases h480 : i < 576
  · have e := checked zone480 (by omega : i - 480 < 96)
    rwa [show 480+(i-480) = i by omega] at e
  by_cases h576 : i < 672
  · have e := checked zone576 (by omega : i - 576 < 96)
    rwa [show 576+(i-576) = i by omega] at e
  by_cases h672 : i < 768
  · have e := checked zone672 (by omega : i - 672 < 96)
    rwa [show 672+(i-672) = i by omega] at e
  by_cases h768 : i < 864
  · have e := checked zone768 (by omega : i - 768 < 96)
    rwa [show 768+(i-768) = i by omega] at e
  by_cases h864 : i < 931
  · have e := checked zone864 (by omega : i - 864 < 67)
    rwa [show 864+(i-864) = i by omega] at e
  omega

end JFive
