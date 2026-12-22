import Conjectures.TriangleLogSaving.J05.Scan

namespace JFive

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem zone0 : check 153 (fun i => connectB (0+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem zone153 : check 153 (fun i => connectB (153+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem zone306 : check 153 (fun i => connectB (306+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem zone459 : check 153 (fun i => connectB (459+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem zone612 : check 153 (fun i => connectB (612+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem zone765 : check 151 (fun i => connectB (765+i)) = true := by decide +kernel

theorem adj_checked {i : ℕ} (hi : i < 916) : connectB i = true := by
  by_cases h0 : i < 153
  · have e := checked zone0 (by omega : i - 0 < 153)
    rwa [show 0+(i-0) = i by omega] at e
  by_cases h153 : i < 306
  · have e := checked zone153 (by omega : i - 153 < 153)
    rwa [show 153+(i-153) = i by omega] at e
  by_cases h306 : i < 459
  · have e := checked zone306 (by omega : i - 306 < 153)
    rwa [show 306+(i-306) = i by omega] at e
  by_cases h459 : i < 612
  · have e := checked zone459 (by omega : i - 459 < 153)
    rwa [show 459+(i-459) = i by omega] at e
  by_cases h612 : i < 765
  · have e := checked zone612 (by omega : i - 612 < 153)
    rwa [show 612+(i-612) = i by omega] at e
  by_cases h765 : i < 916
  · have e := checked zone765 (by omega : i - 765 < 151)
    rwa [show 765+(i-765) = i by omega] at e
  omega

end JFive
