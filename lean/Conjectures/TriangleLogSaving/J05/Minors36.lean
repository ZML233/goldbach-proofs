import Conjectures.TriangleLogSaving.J05.CheckDefs

namespace JFive

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area890 : check 6 (fun i => checkAt (890+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area896 : check 1 (fun i => checkAt (896+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area897 : check 2 (fun i => checkAt (897+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area899 : check 2 (fun i => checkAt (899+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area901 : check 4 (fun i => checkAt (901+i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem area905 : check 1 (fun i => checkAt (905+i)) = true := by decide +kernel

theorem bandOK36 (i : ℕ) (hl : 890 ≤ i) (hr : i < 906) : checkAt i = true := by
  by_cases h890 : i < 896
  · have e := checked area890 (by omega : i - 890 < 6)
    rwa [show 890+(i-890) = i by omega] at e
  by_cases h896 : i < 897
  · have e := checked area896 (by omega : i - 896 < 1)
    rwa [show 896+(i-896) = i by omega] at e
  by_cases h897 : i < 899
  · have e := checked area897 (by omega : i - 897 < 2)
    rwa [show 897+(i-897) = i by omega] at e
  by_cases h899 : i < 901
  · have e := checked area899 (by omega : i - 899 < 2)
    rwa [show 899+(i-899) = i by omega] at e
  by_cases h901 : i < 905
  · have e := checked area901 (by omega : i - 901 < 4)
    rwa [show 901+(i-901) = i by omega] at e
  by_cases h905 : i < 906
  · have e := checked area905 (by omega : i - 905 < 1)
    rwa [show 905+(i-905) = i by omega] at e
  omega

end JFive
