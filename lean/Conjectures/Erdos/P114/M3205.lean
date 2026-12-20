import Conjectures.Erdos.P114.M3136
section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowTop033_ok : grid.topCorrect 6 128 64 radix rowTop033 := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowTop034_ok : grid.topCorrect 6 136 8 radix rowTop034 := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowTop035_ok : grid.topCorrect 6 144 8 radix rowTop035 := by decide +kernel
end EHP.Certificates.SexticLinearStrips.MiddleFourth
end
section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowTop030_ok : grid.topCorrect 6 128 8 radix rowTop030 := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowTop031_ok : grid.topCorrect 6 128 16 radix rowTop031 := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowTop032_ok : grid.topCorrect 6 128 32 radix rowTop032 := by decide +kernel
end EHP.Certificates.SexticLinearStrips.MiddleFourth
end
section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowTop027_ok : grid.topCorrect 6 112 8 radix rowTop027 := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowTop028_ok : grid.topCorrect 6 112 16 radix rowTop028 := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowTop029_ok : grid.topCorrect 6 120 8 radix rowTop029 := by decide +kernel
end EHP.Certificates.SexticLinearStrips.MiddleFourth
end
section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowTop024_ok : grid.topCorrect 6 96 16 radix rowTop024 := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowTop025_ok : grid.topCorrect 6 96 32 radix rowTop025 := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowTop026_ok : grid.topCorrect 6 104 8 radix rowTop026 := by decide +kernel
end EHP.Certificates.SexticLinearStrips.MiddleFourth
end
section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow033_ok : grid.lowCorrect 1 234 6 rowLow033 :=
  grid.lowCorrect_of_window 192 6 1014 lowSpan6 lowSpan6_ok 42 (by decide)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow034_ok : grid.lowCorrect 1 237 3 rowLow034 :=
  grid.lowCorrect_of_window 216 3 975 lowSpan3 lowSpan3_ok 21 (by decide)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow035_ok : grid.lowCorrect 1 240 6 rowLow035 :=
  grid.lowCorrect_of_window 192 6 1014 lowSpan6 lowSpan6_ok 48 (by decide)
end EHP.Certificates.SexticLinearStrips.MiddleFourth
end
section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow030_ok : grid.lowCorrect 1 228 12 rowLow030 :=
  grid.lowCorrect_of_window 48 12 1284 lowSpan12 lowSpan12_ok 180 (by decide)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow031_ok : grid.lowCorrect 1 231 3 rowLow031 :=
  grid.lowCorrect_of_window 216 3 975 lowSpan3 lowSpan3_ok 15 (by decide)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow032_ok : grid.lowCorrect 1 234 3 rowLow032 :=
  grid.lowCorrect_of_window 216 3 975 lowSpan3 lowSpan3_ok 18 (by decide)
end EHP.Certificates.SexticLinearStrips.MiddleFourth
end
section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow027_ok : grid.lowCorrect 1 225 3 rowLow027 :=
  grid.lowCorrect_of_window 216 3 975 lowSpan3 lowSpan3_ok 9 (by decide)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow028_ok : grid.lowCorrect 1 228 3 rowLow028 :=
  grid.lowCorrect_of_window 216 3 975 lowSpan3 lowSpan3_ok 12 (by decide)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow029_ok : grid.lowCorrect 1 228 6 rowLow029 :=
  grid.lowCorrect_of_window 192 6 1014 lowSpan6 lowSpan6_ok 36 (by decide)
end EHP.Certificates.SexticLinearStrips.MiddleFourth
end
section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow024_ok : grid.lowCorrect 1 219 3 rowLow024 :=
  grid.lowCorrect_of_window 216 3 975 lowSpan3 lowSpan3_ok 3 (by decide)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow025_ok : grid.lowCorrect 1 222 3 rowLow025 :=
  grid.lowCorrect_of_window 216 3 975 lowSpan3 lowSpan3_ok 6 (by decide)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow026_ok : grid.lowCorrect 1 222 6 rowLow026 :=
  grid.lowCorrect_of_window 192 6 1014 lowSpan6 lowSpan6_ok 30 (by decide)
end EHP.Certificates.SexticLinearStrips.MiddleFourth
end
