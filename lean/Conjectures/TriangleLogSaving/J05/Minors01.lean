import Conjectures.TriangleLogSaving.J05.CheckDefs

namespace JFive

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area3 : check 1 (fun i => checkAt (3+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area4 : check 1 (fun i => checkAt (4+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area5 : check 1 (fun i => checkAt (5+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area6 : check 1 (fun i => checkAt (6+i)) = true := by decide +kernel

theorem bandOK1 (i : ℕ) (hl : 3 ≤ i) (hr : i < 7) : checkAt i = true := by
  by_cases h3 : i < 4
  · have e := checked area3 (by omega : i - 3 < 1)
    rwa [show 3+(i-3) = i by omega] at e
  by_cases h4 : i < 5
  · have e := checked area4 (by omega : i - 4 < 1)
    rwa [show 4+(i-4) = i by omega] at e
  by_cases h5 : i < 6
  · have e := checked area5 (by omega : i - 5 < 1)
    rwa [show 5+(i-5) = i by omega] at e
  by_cases h6 : i < 7
  · have e := checked area6 (by omega : i - 6 < 1)
    rwa [show 6+(i-6) = i by omega] at e
  omega

end JFive
