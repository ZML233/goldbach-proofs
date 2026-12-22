import Conjectures.TriangleLogSaving.J05.CheckDefs

namespace JFive

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area710 : check 20 (fun i => checkAt (710+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area730 : check 20 (fun i => checkAt (730+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area750 : check 20 (fun i => checkAt (750+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area770 : check 20 (fun i => checkAt (770+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area790 : check 20 (fun i => checkAt (790+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area810 : check 20 (fun i => checkAt (810+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area830 : check 20 (fun i => checkAt (830+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area850 : check 20 (fun i => checkAt (850+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area870 : check 20 (fun i => checkAt (870+i)) = true := by decide +kernel

theorem bandOK35 (i : ℕ) (hl : 710 ≤ i) (hr : i < 890) : checkAt i = true := by
  by_cases h710 : i < 730
  · have e := checked area710 (by omega : i - 710 < 20)
    rwa [show 710+(i-710) = i by omega] at e
  by_cases h730 : i < 750
  · have e := checked area730 (by omega : i - 730 < 20)
    rwa [show 730+(i-730) = i by omega] at e
  by_cases h750 : i < 770
  · have e := checked area750 (by omega : i - 750 < 20)
    rwa [show 750+(i-750) = i by omega] at e
  by_cases h770 : i < 790
  · have e := checked area770 (by omega : i - 770 < 20)
    rwa [show 770+(i-770) = i by omega] at e
  by_cases h790 : i < 810
  · have e := checked area790 (by omega : i - 790 < 20)
    rwa [show 790+(i-790) = i by omega] at e
  by_cases h810 : i < 830
  · have e := checked area810 (by omega : i - 810 < 20)
    rwa [show 810+(i-810) = i by omega] at e
  by_cases h830 : i < 850
  · have e := checked area830 (by omega : i - 830 < 20)
    rwa [show 830+(i-830) = i by omega] at e
  by_cases h850 : i < 870
  · have e := checked area850 (by omega : i - 850 < 20)
    rwa [show 850+(i-850) = i by omega] at e
  by_cases h870 : i < 890
  · have e := checked area870 (by omega : i - 870 < 20)
    rwa [show 870+(i-870) = i by omega] at e
  omega

end JFive
