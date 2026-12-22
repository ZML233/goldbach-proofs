import Conjectures.TriangleLogSaving.J05.Banks

namespace JFive
set_option maxRecDepth 50000 in
set_option maxHeartbeats 60000000 in
theorem marks_ok : check 1075 checkMarks = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem zone0 : check 108 (fun i => checkBank (0+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem zone108 : check 108 (fun i => checkBank (108+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem zone216 : check 108 (fun i => checkBank (216+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem zone324 : check 108 (fun i => checkBank (324+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem zone432 : check 108 (fun i => checkBank (432+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem zone540 : check 108 (fun i => checkBank (540+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem zone648 : check 108 (fun i => checkBank (648+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem zone756 : check 108 (fun i => checkBank (756+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem zone864 : check 108 (fun i => checkBank (864+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem zone972 : check 103 (fun i => checkBank (972+i)) = true := by decide +kernel

theorem verified_bank {i : ℕ} (hi : i < 1075) : checkBank i = true := by
  by_cases h0 : i < 108
  · have e := checked zone0 (by omega : i - 0 < 108)
    rwa [show 0+(i-0) = i by omega] at e
  by_cases h108 : i < 216
  · have e := checked zone108 (by omega : i - 108 < 108)
    rwa [show 108+(i-108) = i by omega] at e
  by_cases h216 : i < 324
  · have e := checked zone216 (by omega : i - 216 < 108)
    rwa [show 216+(i-216) = i by omega] at e
  by_cases h324 : i < 432
  · have e := checked zone324 (by omega : i - 324 < 108)
    rwa [show 324+(i-324) = i by omega] at e
  by_cases h432 : i < 540
  · have e := checked zone432 (by omega : i - 432 < 108)
    rwa [show 432+(i-432) = i by omega] at e
  by_cases h540 : i < 648
  · have e := checked zone540 (by omega : i - 540 < 108)
    rwa [show 540+(i-540) = i by omega] at e
  by_cases h648 : i < 756
  · have e := checked zone648 (by omega : i - 648 < 108)
    rwa [show 648+(i-648) = i by omega] at e
  by_cases h756 : i < 864
  · have e := checked zone756 (by omega : i - 756 < 108)
    rwa [show 756+(i-756) = i by omega] at e
  by_cases h864 : i < 972
  · have e := checked zone864 (by omega : i - 864 < 108)
    rwa [show 864+(i-864) = i by omega] at e
  by_cases h972 : i < 1075
  · have e := checked zone972 (by omega : i - 972 < 103)
    rwa [show 972+(i-972) = i by omega] at e
  omega

end JFive
