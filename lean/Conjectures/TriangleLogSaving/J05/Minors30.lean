import Conjectures.TriangleLogSaving.J05.CheckDefs

namespace JFive

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area386 : check 20 (fun i => checkAt (386+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area406 : check 20 (fun i => checkAt (406+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area426 : check 20 (fun i => checkAt (426+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area446 : check 20 (fun i => checkAt (446+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area466 : check 20 (fun i => checkAt (466+i)) = true := by decide +kernel

theorem bandOK30 (i : ℕ) (hl : 386 ≤ i) (hr : i < 486) : checkAt i = true := by
  by_cases h386 : i < 406
  · have e := checked area386 (by omega : i - 386 < 20)
    rwa [show 386+(i-386) = i by omega] at e
  by_cases h406 : i < 426
  · have e := checked area406 (by omega : i - 406 < 20)
    rwa [show 406+(i-406) = i by omega] at e
  by_cases h426 : i < 446
  · have e := checked area426 (by omega : i - 426 < 20)
    rwa [show 426+(i-426) = i by omega] at e
  by_cases h446 : i < 466
  · have e := checked area446 (by omega : i - 446 < 20)
    rwa [show 446+(i-446) = i by omega] at e
  by_cases h466 : i < 486
  · have e := checked area466 (by omega : i - 466 < 20)
    rwa [show 466+(i-466) = i by omega] at e
  omega

end JFive
