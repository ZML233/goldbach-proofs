import Conjectures.Erdos.P114.M2880
section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowTop021_ok : grid.topCorrect 6 80 16 radix rowTop021 := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowTop022_ok : grid.topCorrect 6 88 8 radix rowTop022 := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowTop023_ok : grid.topCorrect 6 96 8 radix rowTop023 := by decide +kernel
end EHP.Certificates.SexticLinearStrips.MiddleFourth
end
section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowTop018_ok : grid.topCorrect 6 64 64 radix rowTop018 := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowTop019_ok : grid.topCorrect 6 72 8 radix rowTop019 := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowTop020_ok : grid.topCorrect 6 80 8 radix rowTop020 := by decide +kernel
end EHP.Certificates.SexticLinearStrips.MiddleFourth
end
section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowTop015_ok : grid.topCorrect 6 64 8 radix rowTop015 := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowTop016_ok : grid.topCorrect 6 64 16 radix rowTop016 := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowTop017_ok : grid.topCorrect 6 64 32 radix rowTop017 := by decide +kernel
end EHP.Certificates.SexticLinearStrips.MiddleFourth
end
section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowTop012_ok : grid.topCorrect 6 48 8 radix rowTop012 := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowTop013_ok : grid.topCorrect 6 48 16 radix rowTop013 := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowTop014_ok : grid.topCorrect 6 56 8 radix rowTop014 := by decide +kernel
end EHP.Certificates.SexticLinearStrips.MiddleFourth
end
section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow021_ok : grid.lowCorrect 1 216 3 rowLow021 :=
  grid.lowCorrect_of_window 216 3 975 lowSpan3 lowSpan3_ok 0 (by decide)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow022_ok : grid.lowCorrect 1 216 6 rowLow022 :=
  grid.lowCorrect_of_window 192 6 1014 lowSpan6 lowSpan6_ok 24 (by decide)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow023_ok : grid.lowCorrect 1 216 12 rowLow023 :=
  grid.lowCorrect_of_window 48 12 1284 lowSpan12 lowSpan12_ok 168 (by decide)
end EHP.Certificates.SexticLinearStrips.MiddleFourth
end
section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow018_ok : grid.lowCorrect 1 204 6 rowLow018 :=
  grid.lowCorrect_of_window 192 6 1014 lowSpan6 lowSpan6_ok 12 (by decide)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow019_ok : grid.lowCorrect 1 204 12 rowLow019 :=
  grid.lowCorrect_of_window 48 12 1284 lowSpan12 lowSpan12_ok 156 (by decide)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow020_ok : grid.lowCorrect 1 210 6 rowLow020 :=
  grid.lowCorrect_of_window 192 6 1014 lowSpan6 lowSpan6_ok 18 (by decide)
end EHP.Certificates.SexticLinearStrips.MiddleFourth
end
section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow015_ok : grid.lowCorrect 1 192 6 rowLow015 :=
  grid.lowCorrect_of_window 192 6 1014 lowSpan6 lowSpan6_ok 0 (by decide)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow016_ok : grid.lowCorrect 1 192 12 rowLow016 :=
  grid.lowCorrect_of_window 48 12 1284 lowSpan12 lowSpan12_ok 144 (by decide)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow017_ok : grid.lowCorrect 1 198 6 rowLow017 :=
  grid.lowCorrect_of_window 192 6 1014 lowSpan6 lowSpan6_ok 6 (by decide)
end EHP.Certificates.SexticLinearStrips.MiddleFourth
end
section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow012_ok : grid.lowCorrect 1 168 12 rowLow012 :=
  grid.lowCorrect_of_window 48 12 1284 lowSpan12 lowSpan12_ok 120 (by decide)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow013_ok : grid.lowCorrect 1 168 24 rowLow013 :=
  grid.lowCorrect_of_window 0 24 1512 lowSpan24 lowSpan24_ok 168 (by decide)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow014_ok : grid.lowCorrect 1 180 12 rowLow014 :=
  grid.lowCorrect_of_window 48 12 1284 lowSpan12 lowSpan12_ok 132 (by decide)
end EHP.Certificates.SexticLinearStrips.MiddleFourth
end
