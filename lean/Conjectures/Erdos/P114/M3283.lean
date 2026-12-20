import Conjectures.Erdos.P114.M3205
section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowTop045_ok : grid.topCorrect 6 192 8 radix rowTop045 := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowTop046_ok : grid.topCorrect 6 192 16 radix rowTop046 := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowTop047_ok : grid.topCorrect 6 192 32 radix rowTop047 := by decide +kernel
end EHP.Certificates.SexticLinearStrips.MiddleFourth
end
section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowTop042_ok : grid.topCorrect 6 176 8 radix rowTop042 := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowTop043_ok : grid.topCorrect 6 176 16 radix rowTop043 := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowTop044_ok : grid.topCorrect 6 184 8 radix rowTop044 := by decide +kernel
end EHP.Certificates.SexticLinearStrips.MiddleFourth
end
section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowTop039_ok : grid.topCorrect 6 160 16 radix rowTop039 := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowTop040_ok : grid.topCorrect 6 160 32 radix rowTop040 := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowTop041_ok : grid.topCorrect 6 168 8 radix rowTop041 := by decide +kernel
end EHP.Certificates.SexticLinearStrips.MiddleFourth
end
section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowTop036_ok : grid.topCorrect 6 144 16 radix rowTop036 := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowTop037_ok : grid.topCorrect 6 152 8 radix rowTop037 := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowTop038_ok : grid.topCorrect 6 160 8 radix rowTop038 := by decide +kernel
end EHP.Certificates.SexticLinearStrips.MiddleFourth
end
section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow045_ok : grid.lowCorrect 1 276 12 rowLow045 :=
  grid.lowCorrect_of_window 48 12 1284 lowSpan12 lowSpan12_ok 228 (by decide)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow046_ok : grid.lowCorrect 1 288 12 rowLow046 :=
  grid.lowCorrect_of_window 48 12 1284 lowSpan12 lowSpan12_ok 240 (by decide)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow047_ok : grid.lowCorrect 1 288 24 rowLow047 :=
  grid.lowCorrect_of_window 0 24 1512 lowSpan24 lowSpan24_ok 288 (by decide)
end EHP.Certificates.SexticLinearStrips.MiddleFourth
end
section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow042_ok : grid.lowCorrect 1 264 12 rowLow042 :=
  grid.lowCorrect_of_window 48 12 1284 lowSpan12 lowSpan12_ok 216 (by decide)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow043_ok : grid.lowCorrect 1 264 24 rowLow043 :=
  grid.lowCorrect_of_window 0 24 1512 lowSpan24 lowSpan24_ok 264 (by decide)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow044_ok : grid.lowCorrect 1 270 6 rowLow044 :=
  grid.lowCorrect_of_window 192 6 1014 lowSpan6 lowSpan6_ok 78 (by decide)
end EHP.Certificates.SexticLinearStrips.MiddleFourth
end
section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow039_ok : grid.lowCorrect 1 252 12 rowLow039 :=
  grid.lowCorrect_of_window 48 12 1284 lowSpan12 lowSpan12_ok 204 (by decide)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow040_ok : grid.lowCorrect 1 258 6 rowLow040 :=
  grid.lowCorrect_of_window 192 6 1014 lowSpan6 lowSpan6_ok 66 (by decide)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow041_ok : grid.lowCorrect 1 264 6 rowLow041 :=
  grid.lowCorrect_of_window 192 6 1014 lowSpan6 lowSpan6_ok 72 (by decide)
end EHP.Certificates.SexticLinearStrips.MiddleFourth
end
section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow036_ok : grid.lowCorrect 1 240 12 rowLow036 :=
  grid.lowCorrect_of_window 48 12 1284 lowSpan12 lowSpan12_ok 192 (by decide)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow037_ok : grid.lowCorrect 1 246 6 rowLow037 :=
  grid.lowCorrect_of_window 192 6 1014 lowSpan6 lowSpan6_ok 54 (by decide)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow038_ok : grid.lowCorrect 1 252 6 rowLow038 :=
  grid.lowCorrect_of_window 192 6 1014 lowSpan6 lowSpan6_ok 60 (by decide)
end EHP.Certificates.SexticLinearStrips.MiddleFourth
end
