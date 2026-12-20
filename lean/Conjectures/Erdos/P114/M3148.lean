import Conjectures.Erdos.P114.M2892
section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowTop015_ok : grid.topCorrect 6 128 32 radix rowTop015 := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowTop016_ok : grid.topCorrect 6 128 64 radix rowTop016 := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowTop017_ok : grid.topCorrect 6 144 16 radix rowTop017 := by decide +kernel
end EHP.Certificates.SexticLinearStrips.SmallFourth
end
section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowTop012_ok : grid.topCorrect 6 96 32 radix rowTop012 := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowTop013_ok : grid.topCorrect 6 112 16 radix rowTop013 := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowTop014_ok : grid.topCorrect 6 128 16 radix rowTop014 := by decide +kernel
end EHP.Certificates.SexticLinearStrips.SmallFourth
end
section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow021_ok : grid.lowCorrect 1 168 12 rowLow021 :=
  grid.lowCorrect_of_window 0 12 1524 lowSpan12 lowSpan12_ok 168 (by decide)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow022_ok : grid.lowCorrect 1 180 6 rowLow022 :=
  grid.lowCorrect_of_window 36 6 1458 lowSpan6 lowSpan6_ok 144 (by decide)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow023_ok : grid.lowCorrect 1 180 12 rowLow023 :=
  grid.lowCorrect_of_window 0 12 1524 lowSpan12 lowSpan12_ok 180 (by decide)
end EHP.Certificates.SexticLinearStrips.SmallFourth
end
section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow018_ok : grid.lowCorrect 1 132 12 rowLow018 :=
  grid.lowCorrect_of_window 0 12 1524 lowSpan12 lowSpan12_ok 132 (by decide)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow019_ok : grid.lowCorrect 1 144 12 rowLow019 :=
  grid.lowCorrect_of_window 0 12 1524 lowSpan12 lowSpan12_ok 144 (by decide)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow020_ok : grid.lowCorrect 1 156 12 rowLow020 :=
  grid.lowCorrect_of_window 0 12 1524 lowSpan12 lowSpan12_ok 156 (by decide)
end EHP.Certificates.SexticLinearStrips.SmallFourth
end
section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow015_ok : grid.lowCorrect 1 96 12 rowLow015 :=
  grid.lowCorrect_of_window 0 12 1524 lowSpan12 lowSpan12_ok 96 (by decide)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow016_ok : grid.lowCorrect 1 108 12 rowLow016 :=
  grid.lowCorrect_of_window 0 12 1524 lowSpan12 lowSpan12_ok 108 (by decide)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow017_ok : grid.lowCorrect 1 120 12 rowLow017 :=
  grid.lowCorrect_of_window 0 12 1524 lowSpan12 lowSpan12_ok 120 (by decide)
end EHP.Certificates.SexticLinearStrips.SmallFourth
end
section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow012_ok : grid.lowCorrect 1 84 6 rowLow012 :=
  grid.lowCorrect_of_window 36 6 1458 lowSpan6 lowSpan6_ok 48 (by decide)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow013_ok : grid.lowCorrect 1 84 12 rowLow013 :=
  grid.lowCorrect_of_window 0 12 1524 lowSpan12 lowSpan12_ok 84 (by decide)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow014_ok : grid.lowCorrect 1 90 6 rowLow014 :=
  grid.lowCorrect_of_window 36 6 1458 lowSpan6 lowSpan6_ok 54 (by decide)
end EHP.Certificates.SexticLinearStrips.SmallFourth
end
